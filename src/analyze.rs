//! Offline analysis of an EE-EL output (el(F), possibly cut off by a timeout):
//! set sizes, and per argument |el(a)|.
//!
//! A set `E ∈ el(F)` lies in `el(b)` only for those members `b` it is minimal
//! for, so `|el(a)|` is not just "number of sets containing a".
//!
//! For a complete el(F) (the run finished) this is pure set bookkeeping:
//! `E ∈ el(a)` iff `a ∈ E` and no `E' ∈ el(F)` has `a ∈ E' ⊊ E`. (An admissible
//! `S ⊊ E` with `a ∈ S` is a union of members of el(F) inside it, one of which
//! contains `a`.) So the owners of `E` are `E` minus the union of the members
//! of el(F) strictly inside it, and `E` is not elementary at all iff that
//! leaves nothing. For a partial el(F) a smaller `E'` may be missing, so every
//! member is checked with `is_elementary_local`.

use std::fmt::Write as _;

use anyhow::{bail, Context, Result};

use crate::af::{Af, Scratch};
use crate::stats::SizeStats;

pub struct Analysis {
    /// sizes of the sets in el(F)
    pub sizes: SizeStats,
    /// per_arg[a] = |el(a)| (among the sets given)
    pub per_arg: Vec<u64>,
    /// owners[k] = number of members b with set k in el(b) (input order)
    pub owners: Vec<u32>,
    /// a trailing line without '\n' was ignored (output cut by a kill)
    pub truncated_line: bool,
}

/// Parse the `w ...` lines of an EE-EL output (1-based, any order).
/// An unterminated last line is dropped: after a kill it may be cut mid-set.
pub fn parse_sets(text: &str, n: usize) -> Result<(Vec<Vec<u32>>, bool)> {
    let (body, truncated) = match text.rfind('\n') {
        Some(i) => (&text[..=i], i + 1 < text.len()),
        None => ("", !text.is_empty()),
    };
    let mut sets = Vec::new();
    for (lineno, line) in body.lines().enumerate() {
        let mut it = line.split_whitespace();
        if it.next() != Some("w") {
            continue;
        }
        let mut e = Vec::new();
        for tok in it {
            let i: usize = tok.parse().with_context(|| format!("line {}: bad argument '{tok}'", lineno + 1))?;
            if i == 0 || i > n {
                bail!("line {}: argument {i} out of range 1..={n}", lineno + 1);
            }
            e.push((i - 1) as u32);
        }
        e.sort_unstable();
        e.dedup();
        sets.push(e);
    }
    Ok((sets, truncated))
}

/// Analyze the given sets; fails if one is not admissible or not elementary
/// for any of its members (i.e. not in el(F)). `complete`: the sets are all
/// of el(F) (see the module doc); otherwise each member is checked on `af`.
pub fn analyze(af: &Af, sets: &[Vec<u32>], truncated_line: bool, complete: bool) -> Result<Analysis> {
    let mut sizes = SizeStats::default();
    let mut member = vec![false; af.n];
    for (k, e) in sets.iter().enumerate() {
        if !admissible_local(af, e, &mut member) {
            bail!("set #{} is not admissible", k + 1);
        }
        sizes.add(e.len());
    }
    let (per_arg, owners) = if complete { per_arg_complete(af.n, sets)? } else { per_arg_local(af, sets)? };
    Ok(Analysis { sizes, per_arg, owners, truncated_line })
}

/// |el(a)| from a complete el(F): owners(E) = E \ ⋃{E' ∈ sets : E' ⊊ E}.
///
/// All pairs (E', E) with |E'| < |E| are tested. The arguments in some set are
/// renumbered densely and every set becomes a bitset of W = ⌈|⋃ sets| / 64⌉
/// words, stored contiguously in size order, so one pair test is W and-nots
/// over a stream. The sets E are split over threads.
fn per_arg_complete(n: usize, sets: &[Vec<u32>]) -> Result<(Vec<u64>, Vec<u32>)> {
    // by size, so the strictly smaller sets of E are a prefix
    let mut order: Vec<usize> = (0..sets.len()).collect();
    order.sort_unstable_by(|&i, &j| sets[i].len().cmp(&sets[j].len()).then_with(|| sets[i].cmp(&sets[j])));
    for w in order.windows(2) {
        if sets[w[0]] == sets[w[1]] {
            bail!("set #{} occurs twice", w[1].max(w[0]) + 1);
        }
    }
    // dense numbering of the arguments that occur in some set
    let mut dense = vec![u32::MAX; n];
    let mut arg_of: Vec<u32> = Vec::new();
    for e in sets {
        for &x in e {
            if dense[x as usize] == u32::MAX {
                dense[x as usize] = arg_of.len() as u32;
                arg_of.push(x);
            }
        }
    }
    let w = arg_of.len().div_ceil(64).max(1);
    let words = order.len().checked_mul(w).filter(|&t| t <= 1 << 30).with_context(|| {
        format!("{} sets x {} words: too large for the dense bitsets", order.len(), w)
    })?;
    let mut bits = vec![0u64; words];
    for (pos, &i) in order.iter().enumerate() {
        let row = &mut bits[pos * w..(pos + 1) * w];
        for &x in &sets[i] {
            let d = dense[x as usize] as usize;
            row[d / 64] |= 1 << (d % 64);
        }
    }
    // smaller[pos]: number of sets strictly smaller than the one at pos
    let mut smaller = vec![0usize; order.len()];
    for pos in 1..order.len() {
        smaller[pos] = if sets[order[pos]].len() == sets[order[pos - 1]].len() { smaller[pos - 1] } else { pos };
    }

    let threads = std::thread::available_parallelism().map_or(1, |t| t.get()).min(order.len().max(1));
    let (bits, smaller, order, arg_of) = (&bits, &smaller, &order, &arg_of);
    let work = move |t: usize| -> Result<(Vec<u64>, Vec<(usize, u32)>)> {
        let mut per_arg = vec![0u64; n];
        let mut own_of = Vec::new();
        let mut covered = vec![0u64; w];
        // interleaved positions: the cost grows with the position
        for pos in (t..order.len()).step_by(threads) {
            let e = &bits[pos * w..(pos + 1) * w];
            covered.fill(0);
            for sub in bits[..smaller[pos] * w].chunks_exact(w) {
                if sub.iter().zip(e).all(|(s, x)| s & !x == 0) {
                    for (c, s) in covered.iter_mut().zip(sub) {
                        *c |= s;
                    }
                }
            }
            let mut owners = 0;
            for (k, (x, c)) in e.iter().zip(&covered).enumerate() {
                let mut own = x & !c;
                owners += own.count_ones();
                while own != 0 {
                    per_arg[arg_of[k * 64 + own.trailing_zeros() as usize] as usize] += 1;
                    own &= own - 1;
                }
            }
            if owners == 0 {
                bail!("set #{} is not elementary for any member", order[pos] + 1);
            }
            own_of.push((order[pos], owners));
        }
        Ok((per_arg, own_of))
    };
    let parts: Vec<Result<(Vec<u64>, Vec<(usize, u32)>)>> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads).map(|t| s.spawn(move || work(t))).collect();
        hs.into_iter().map(|h| h.join().expect("analyze thread panicked")).collect()
    });
    let mut per_arg = vec![0u64; n];
    let mut owners = vec![0u32; sets.len()];
    for p in parts {
        let (pa, own_of) = p?;
        for (acc, c) in per_arg.iter_mut().zip(pa) {
            *acc += c;
        }
        for (k, o) in own_of {
            owners[k] = o;
        }
    }
    Ok((per_arg, owners))
}

/// |el(a)| from a possibly partial el(F): `is_elementary_local` per member.
fn per_arg_local(af: &Af, sets: &[Vec<u32>]) -> Result<(Vec<u64>, Vec<u32>)> {
    let mut per_arg = vec![0u64; af.n];
    let mut all_owners = Vec::with_capacity(sets.len());
    let mut sc = Scratch::new(af.n);
    for (k, e) in sets.iter().enumerate() {
        let mut owners = 0;
        for &b in e {
            if af.is_elementary_local(e, b as usize, true, &mut sc) {
                per_arg[b as usize] += 1;
                owners += 1;
            }
        }
        if owners == 0 {
            bail!("set #{} is not elementary for any member", k + 1);
        }
        all_owners.push(owners);
    }
    Ok((per_arg, all_owners))
}

/// Admissibility of a member list in O(Σ deg), with a reusable n-sized mask.
fn admissible_local(af: &Af, e: &[u32], member: &mut [bool]) -> bool {
    for &i in e {
        member[i as usize] = true;
    }
    let ok = e.iter().all(|&i| {
        let i = i as usize;
        af.inc[i].iter().all(|&d| !member[d as usize] && af.inc[d as usize].iter().any(|&c| member[c as usize]))
    });
    for &i in e {
        member[i as usize] = false;
    }
    ok
}

impl Analysis {
    /// One `key=value` line. `*_el_arg` are over all n arguments (rejected
    /// ones count 0); `mean_el_arg_cred` only over arguments with |el(a)| > 0.
    pub fn line(&self, n: usize) -> String {
        let mut per = SizeStats::default();
        let mut cred = 0u64;
        let mut sum = 0u128;
        for &c in &self.per_arg {
            per.add(c as usize);
            cred += (c > 0) as u64;
            sum += c as u128;
        }
        let mut s = format!("n={n} count={} {}", self.sizes.count(), self.sizes.fields());
        write!(
            s,
            " credulous={cred} sum_el_arg={sum} {} mean_el_arg_cred={} truncated_line={}",
            per.fields_named("el_arg"),
            if cred > 0 { format!("{:.3}", sum as f64 / cred as f64) } else { String::new() },
            self.truncated_line
        )
        .unwrap();
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::brute::{el_af, el_arg, random_af, Rng};

    fn render(sets: &[Vec<u32>]) -> String {
        sets.iter()
            .map(|e| format!("w{}\n", e.iter().map(|i| format!(" {}", i + 1)).collect::<String>()))
            .collect()
    }

    #[test]
    fn per_arg_matches_brute_force() {
        let mut rng = Rng::new(11);
        for round in 0..1500 {
            let n = 1 + round % 13;
            let af = random_af(&mut rng, n, [0.1, 0.2, 0.3][round % 3]);
            let all: Vec<Vec<u32>> = el_af(&af).into_iter().collect();
            let (sets, tr) = parse_sets(&render(&all), n).unwrap();
            assert!(!tr);
            for complete in [false, true] {
                let an = analyze(&af, &sets, tr, complete).unwrap();
                assert_eq!(an.sizes.count(), all.len() as u64);
                for a in 0..n {
                    assert_eq!(an.per_arg[a], el_arg(&af, a).len() as u64, "af {af:?} a={a} complete={complete}");
                }
            }
        }
    }

    #[test]
    fn partial_output_and_truncated_line() {
        let mut rng = Rng::new(5);
        let af = (0..)
            .map(|_| random_af(&mut rng, 10, 0.15))
            .find(|af| el_af(af).len() >= 3)
            .unwrap();
        let all: Vec<Vec<u32>> = el_af(&af).into_iter().collect();
        // a prefix of the output plus a cut-off line, as after a SIGKILL
        let text = format!("{}w 1 2", render(&all[..2]));
        let (sets, tr) = parse_sets(&text, af.n).unwrap();
        assert!(tr);
        assert_eq!(sets, all[..2].to_vec());
        let an = analyze(&af, &sets, tr, false).unwrap();
        for a in 0..af.n {
            let exact = el_arg(&af, a).iter().filter(|e| all[..2].contains(e)).count() as u64;
            assert_eq!(an.per_arg[a], exact);
        }
    }

    #[test]
    fn rejects_non_elementary() {
        // 1 <-> 2, 3 unattacked: {1,3} is admissible but minimal for neither
        let af = Af::new(3, [(0, 1), (1, 0)]);
        let (sets, _) = parse_sets("w 1 3\n", 3).unwrap();
        assert!(analyze(&af, &sets, false, false).is_err());
        let (sets, _) = parse_sets("w 1 2\n", 3).unwrap();
        assert!(analyze(&af, &sets, false, false).is_err());
        assert!(analyze(&af, &sets, false, true).is_err());
        // complete mode: {1,3} is the union of the smaller {1} and {3}
        let (sets, _) = parse_sets("w 1\nw 3\nw 1 3\n", 3).unwrap();
        assert!(analyze(&af, &sets, false, true).is_err());
        let (sets, _) = parse_sets("w 1\nw 1\n", 3).unwrap();
        assert!(analyze(&af, &sets, false, true).is_err());
    }

    #[test]
    fn complete_matches_local_on_wide_frameworks() {
        // disjoint union of small random AFs with n > 64, so sets span several
        // bitset words; el of the union is the union of the parts' el, shifted
        let mut rng = Rng::new(23);
        for round in 0..200 {
            let (mut n, mut att, mut all) = (0usize, Vec::new(), Vec::new());
            while n <= 64 + round % 60 {
                let k = 3 + n % 7;
                let part = random_af(&mut rng, k, [0.15, 0.25][round % 2]);
                for (i, out) in part.out.iter().enumerate() {
                    att.extend(out.iter().map(|&j| ((n + i) as u32, n as u32 + j)));
                }
                all.extend(el_af(&part).into_iter().map(|e| e.iter().map(|&x| x + n as u32).collect::<Vec<_>>()));
                n += k;
            }
            if all.is_empty() {
                continue;
            }
            let af = Af::new(n, att);
            let fast = analyze(&af, &all, false, true).unwrap();
            let slow = analyze(&af, &all, false, false).unwrap();
            assert_eq!(fast.per_arg, slow.per_arg);
        }
    }
}

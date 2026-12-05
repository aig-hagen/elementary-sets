//! Argumentation frameworks, ICCMA parsing, and the polynomial-time building
//! blocks used by the solver: ancestors, grounded extension, largest
//! admissible subset and shrinking to an elementary set.

use std::fs;
use std::io::{BufRead, BufReader};
use std::path::Path;

use anyhow::{bail, Context, Result};

/// An AF over arguments `0..n`. Attacks are stored in both directions.
#[derive(Debug, Clone)]
pub struct Af {
    pub n: usize,
    /// `out[i]` = arguments attacked by `i`
    pub out: Vec<Vec<u32>>,
    /// `inc[i]` = arguments attacking `i`
    pub inc: Vec<Vec<u32>>,
}

impl Af {
    pub fn new(n: usize, attacks: impl IntoIterator<Item = (u32, u32)>) -> Self {
        let mut out = vec![Vec::new(); n];
        let mut inc = vec![Vec::new(); n];
        for (a, b) in attacks {
            out[a as usize].push(b);
            inc[b as usize].push(a);
        }
        for v in out.iter_mut().chain(inc.iter_mut()) {
            v.sort_unstable();
            v.dedup();
        }
        Af { n, out, inc }
    }

    /// Parse the ICCMA'23+ format: `p af <n>` header, then one `i j` attack
    /// per line (1-based), `#` starts a comment.
    pub fn parse_iccma(text: &str) -> Result<Self> {
        let mut n: Option<usize> = None;
        let mut attacks = Vec::new();
        for (lineno, line) in text.lines().enumerate() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let mut it = line.split_whitespace();
            let first = it.next().unwrap();
            if first == "p" {
                if it.next() != Some("af") {
                    bail!("line {}: expected 'p af <n>'", lineno + 1);
                }
                n = Some(it.next().context("missing n")?.parse()?);
                continue;
            }
            let nn = n.context("attack before 'p af' header")?;
            let a: usize = first.parse().with_context(|| format!("line {}", lineno + 1))?;
            let b: usize = it
                .next()
                .with_context(|| format!("line {}: missing target", lineno + 1))?
                .parse()?;
            if a == 0 || b == 0 || a > nn || b > nn {
                bail!("line {}: argument out of range", lineno + 1);
            }
            attacks.push(((a - 1) as u32, (b - 1) as u32));
        }
        Ok(Af::new(n.context("missing 'p af' header")?, attacks))
    }

    /// The number of arguments from the `p af <n>` header of an ICCMA file,
    /// without reading the attacks.
    pub fn read_n(path: &Path) -> Result<usize> {
        let file = fs::File::open(path).with_context(|| format!("reading {}", path.display()))?;
        for line in BufReader::new(file).lines() {
            let line = line?;
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let mut it = line.split_whitespace();
            if it.next() != Some("p") || it.next() != Some("af") {
                break;
            }
            return Ok(it.next().context("missing n")?.parse()?);
        }
        bail!("{}: expected 'p af <n>' header", path.display())
    }

    pub fn from_file(path: &Path) -> Result<Self> {
        let text = fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        Self::parse_iccma(&text)
    }

    pub fn num_attacks(&self) -> usize {
        self.out.iter().map(Vec::len).sum()
    }

    /// `anc(a)`: `a` plus every argument with a directed path to `a`.
    pub fn ancestors(&self, a: usize) -> Vec<bool> {
        let mut mask = vec![false; self.n];
        let mut stack = vec![a];
        mask[a] = true;
        while let Some(x) = stack.pop() {
            for &y in &self.inc[x] {
                if !mask[y as usize] {
                    mask[y as usize] = true;
                    stack.push(y as usize);
                }
            }
        }
        mask
    }

    /// Grounded extension `G` and the set `G⁺` of arguments it attacks,
    /// restricted to `scope` (a set closed under attackers, e.g. `ancestors(a)`;
    /// `None` = all arguments): on `scope` the result equals the global one,
    /// outside it everything is false. Cost O(|R ∩ scope|) plus the size-n allocations.
    pub fn grounded_within(&self, scope: Option<&[bool]>) -> (Vec<bool>, Vec<bool>) {
        let inside = |i: usize| scope.is_none_or(|s| s[i]);
        let mut g_in = vec![false; self.n];
        let mut g_out = vec![false; self.n];
        // live[i] = number of attackers of i that are not (yet) out
        let mut live: Vec<usize> = self.inc.iter().map(Vec::len).collect();
        let mut work: Vec<usize> = (0..self.n).filter(|&i| live[i] == 0 && inside(i)).collect();
        while let Some(i) = work.pop() {
            if g_in[i] || g_out[i] {
                continue;
            }
            g_in[i] = true;
            for &j in &self.out[i] {
                let j = j as usize;
                if g_out[j] || !inside(j) {
                    continue;
                }
                g_out[j] = true;
                for &k in &self.out[j] {
                    let k = k as usize;
                    if !inside(k) {
                        continue;
                    }
                    live[k] -= 1;
                    if live[k] == 0 && !g_in[k] && !g_out[k] {
                        work.push(k);
                    }
                }
            }
        }
        (g_in, g_out)
    }

    /// `NC` on `scope` (a set closed under attackers, listed in `args`): the
    /// least set containing every self-attacker, and `b` whenever some
    /// attacker `d` of `b` has all its attackers in `NC`. No admissible set
    /// contains a member (it would have to attack `d`), and `NC ⊇ G⁺`.
    /// Cost O(|R ∩ scope|) plus the size-n allocations.
    pub fn not_contained(&self, args: &[usize], scope: &[bool]) -> Vec<bool> {
        let mut nc = vec![false; self.n];
        // live[d] = number of attackers of d not (yet) in NC
        let mut live = vec![0usize; self.n];
        let mut fire = Vec::new(); // d with d⁻ ⊆ NC: all targets of d join NC
        let mut add = Vec::new(); // pending members of NC
        for &d in args {
            live[d] = self.inc[d].len();
            if live[d] == 0 {
                fire.push(d);
            }
            if self.inc[d].binary_search(&(d as u32)).is_ok() {
                add.push(d);
            }
        }
        loop {
            if let Some(b) = add.pop() {
                if nc[b] {
                    continue;
                }
                nc[b] = true;
                for &d in &self.out[b] {
                    let d = d as usize;
                    if scope[d] {
                        live[d] -= 1;
                        if live[d] == 0 {
                            fire.push(d);
                        }
                    }
                }
            } else if let Some(d) = fire.pop() {
                add.extend(
                    self.out[d]
                        .iter()
                        .map(|&b| b as usize)
                        .filter(|&b| scope[b] && !nc[b]),
                );
            } else {
                return nc;
            }
        }
    }

    /// `cl(E)` on `scope` (closed under attackers, listed in `args`) for an
    /// admissible `e ⊆ scope`: the least fixpoint of the characteristic
    /// function above `e`, i.e. the least complete extension containing `e`.
    /// Returns the member mask and the mask of arguments it attacks.
    /// Cost O(|R ∩ scope|) plus the size-n allocations.
    pub fn closure(&self, e: &[u32], args: &[usize], scope: &[bool]) -> (Vec<bool>, Vec<bool>) {
        let mut in_t = vec![false; self.n];
        let mut attacked = vec![false; self.n];
        // und[c] = number of attackers of c not (yet) attacked by the set
        let mut und = vec![0usize; self.n];
        let mut work: Vec<usize> = e.iter().map(|&i| i as usize).collect();
        for &c in args {
            und[c] = self.inc[c].len();
            if und[c] == 0 {
                work.push(c);
            }
        }
        while let Some(x) = work.pop() {
            if in_t[x] {
                continue;
            }
            in_t[x] = true;
            for &d in &self.out[x] {
                let d = d as usize;
                if !scope[d] || attacked[d] {
                    continue;
                }
                attacked[d] = true;
                for &c in &self.out[d] {
                    let c = c as usize;
                    if scope[c] {
                        und[c] -= 1;
                        if und[c] == 0 {
                            work.push(c);
                        }
                    }
                }
            }
        }
        (in_t, attacked)
    }

    /// Largest admissible subset of a conflict-free set `t` (sorted member
    /// list): repeatedly drop members that `t` does not defend.
    /// Cost O(Σ_{c∈t} deg(c)); scratch arrays are reused.
    pub fn max_admissible_local(&self, t: &[u32], sc: &mut Scratch) -> Vec<u32> {
        for &c in t {
            sc.in_t[c as usize] = true;
        }
        for &c in t {
            for &d in &self.out[c as usize] {
                let d = d as usize;
                if sc.cnt[d] == 0 {
                    sc.touched.push(d as u32);
                }
                sc.cnt[d] += 1;
            }
        }
        let mut work: Vec<u32> = t
            .iter()
            .copied()
            .filter(|&c| self.inc[c as usize].iter().any(|&d| sc.cnt[d as usize] == 0))
            .collect();
        while let Some(c) = work.pop() {
            let c = c as usize;
            if !sc.in_t[c] {
                continue;
            }
            sc.in_t[c] = false;
            for &d in &self.out[c] {
                let d = d as usize;
                sc.cnt[d] -= 1;
                if sc.cnt[d] == 0 {
                    for &c2 in &self.out[d] {
                        if sc.in_t[c2 as usize] {
                            work.push(c2);
                        }
                    }
                }
            }
        }
        let res: Vec<u32> = t.iter().copied().filter(|&c| sc.in_t[c as usize]).collect();
        // reset scratch
        for &c in t {
            sc.in_t[c as usize] = false;
        }
        for &d in &sc.touched {
            sc.cnt[d as usize] = 0;
        }
        sc.touched.clear();
        res
    }

    /// Necessity propagation on an admissible member list `cur ∋ a`: marks in
    /// `sc.nec` arguments that can provably not be removed. Start from `a`; if
    /// `c` is marked and `b` is the only member attacking some attacker `d` of
    /// `c`, then `b` is marked (no subset without `b` keeps `c`). Sound for all
    /// subsets of `cur` that still contain the marked arguments.
    fn mark_necessary(&self, cur: &[u32], a: usize, sc: &mut Scratch) {
        for &c in cur {
            sc.in_t[c as usize] = true;
        }
        for &c in cur {
            for &d in &self.out[c as usize] {
                let d = d as usize;
                if sc.cnt[d] == 0 {
                    sc.touched.push(d as u32);
                }
                sc.cnt[d] += 1;
            }
        }
        let mut stack = vec![a];
        sc.nec[a] = true;
        sc.nec_marked.push(a as u32);
        while let Some(c) = stack.pop() {
            for &d in &self.inc[c] {
                if sc.cnt[d as usize] != 1 {
                    continue;
                }
                // the unique member attacking d
                let b = self.inc[d as usize].iter().copied().find(|&e| sc.in_t[e as usize]);
                if let Some(b) = b {
                    if !sc.nec[b as usize] {
                        sc.nec[b as usize] = true;
                        sc.nec_marked.push(b);
                        stack.push(b as usize);
                    }
                }
            }
        }
        for &c in cur {
            sc.in_t[c as usize] = false;
        }
        for &d in &sc.touched {
            sc.cnt[d as usize] = 0;
        }
        sc.touched.clear();
    }

    fn clear_necessary(sc: &mut Scratch) {
        for &b in &sc.nec_marked {
            sc.nec[b as usize] = false;
        }
        sc.nec_marked.clear();
    }

    /// Shrink an admissible sorted member list `s ∋ a` to an elementary set
    /// of `a` inside `s`. Removal is only tried for arguments not marked by
    /// `mark_necessary` (re-propagated after every successful removal). One
    /// pass suffices since the largest admissible subset is monotone.
    pub fn shrink_local(&self, s: &[u32], a: usize, sc: &mut Scratch) -> Vec<u32> {
        let a32 = a as u32;
        let mut cur = s.to_vec();
        self.mark_necessary(&cur, a, sc);
        for &b in s {
            if b == a32 || sc.nec[b as usize] {
                continue;
            }
            let Ok(pos) = cur.binary_search(&b) else { continue };
            let mut t = cur.clone();
            t.remove(pos);
            let m = self.max_admissible_local(&t, sc);
            if m.binary_search(&a32).is_ok() {
                cur = m;
                Self::clear_necessary(sc);
                self.mark_necessary(&cur, a, sc);
            }
        }
        Self::clear_necessary(sc);
        cur
    }
}

/// Reusable n-sized scratch space for the localized routines.
pub struct Scratch {
    cnt: Vec<u32>,
    in_t: Vec<bool>,
    touched: Vec<u32>,
    nec: Vec<bool>,
    nec_marked: Vec<u32>,
}

impl Scratch {
    pub fn new(n: usize) -> Self {
        Scratch {
            cnt: vec![0; n],
            in_t: vec![false; n],
            touched: Vec::new(),
            nec: vec![false; n],
            nec_marked: Vec::new(),
        }
    }
}

pub fn mask_to_vec(m: &[bool]) -> Vec<u32> {
    (0..m.len()).filter(|&i| m[i]).map(|i| i as u32).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse() {
        let af = Af::parse_iccma("p af 3\n# c\n1 2\n2 3\n3 3\n").unwrap();
        assert_eq!(af.n, 3);
        assert_eq!(af.out[0], vec![1]);
        assert_eq!(af.inc[2], vec![1, 2]);
    }

    #[test]
    fn read_n() {
        let dir = std::env::temp_dir().join(format!("elementary-sets-test-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let (good, bad) = (dir.join("good.af"), dir.join("bad.af"));
        fs::write(&good, "# c\n\np af 7\n1 2\n").unwrap();
        fs::write(&bad, "1 2\np af 7\n").unwrap();
        assert_eq!(Af::read_n(&good).unwrap(), 7);
        assert!(Af::read_n(&bad).is_err());
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn f1_shrink() {
        // F1 from the paper: a=0 b=1 c=2 d=3 e=4 f=5
        let af = Af::new(6, [(1, 0), (2, 1), (3, 1), (2, 4), (4, 2), (3, 5), (5, 3), (5, 5)]);
        let mut sc = Scratch::new(6);
        // {a, c, d} is admissible but not minimal for a
        let e = af.shrink_local(&[0, 2, 3], 0, &mut sc);
        assert!(e == vec![0, 2] || e == vec![0, 3], "{e:?}");
        assert_eq!(af.shrink_local(&[3], 3, &mut sc), vec![3]);
    }
}

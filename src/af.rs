//! Argumentation frameworks, ICCMA parsing, and the polynomial-time building
//! blocks used by the solver: ancestors, largest admissible subset, shrinking
//! and verification of elementary sets.

use std::fs;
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

    /// Grounded extension `G` and the set `G⁺` of arguments it attacks.
    /// Worklist version, O(|R|).
    #[allow(dead_code)] // tests; the solver calls grounded_within
    pub fn grounded(&self) -> (Vec<bool>, Vec<bool>) {
        self.grounded_within(None)
    }

    /// `grounded`, restricted to `scope` (a set closed under attackers, e.g.
    /// `ancestors(a)`): on `scope` the result equals the global one, outside it
    /// everything is false. Cost O(|R ∩ scope|) plus the size-n allocations.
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

    pub fn is_conflict_free(&self, s: &[bool]) -> bool {
        (0..self.n).all(|i| !s[i] || self.out[i].iter().all(|&j| !s[j as usize]))
    }

    pub fn is_admissible(&self, s: &[bool]) -> bool {
        self.is_conflict_free(s)
            && (0..self.n).all(|i| {
                !s[i]
                    || self.inc[i]
                        .iter()
                        .all(|&d| self.inc[d as usize].iter().any(|&e| s[e as usize]))
            })
    }

    /// Largest admissible subset of a conflict-free set `t`: repeatedly drop
    /// members that `t` does not defend. Worklist version, O(|R|).
    pub fn max_admissible(&self, t: &[bool]) -> Vec<bool> {
        let mut s = t.to_vec();
        // cnt[d] = number of members of s attacking d
        let mut cnt = vec![0u32; self.n];
        for i in 0..self.n {
            if s[i] {
                for &d in &self.out[i] {
                    cnt[d as usize] += 1;
                }
            }
        }
        let mut work: Vec<usize> = (0..self.n)
            .filter(|&c| s[c] && self.inc[c].iter().any(|&d| cnt[d as usize] == 0))
            .collect();
        while let Some(c) = work.pop() {
            if !s[c] {
                continue;
            }
            s[c] = false;
            for &d in &self.out[c] {
                let d = d as usize;
                cnt[d] -= 1;
                if cnt[d] == 0 {
                    // d is no longer counter-attacked: everything d attacks falls
                    for &c2 in &self.out[d] {
                        if s[c2 as usize] {
                            work.push(c2 as usize);
                        }
                    }
                }
            }
        }
        s
    }

    /// Shrink an admissible set `s` containing `a` to an elementary set of `a`
    /// inside `s`. One pass suffices since `max_admissible` is monotone.
    pub fn shrink(&self, s: &[bool], a: usize) -> Vec<bool> {
        debug_assert!(s[a] && self.is_admissible(s));
        let mut cur = s.to_vec();
        for b in 0..self.n {
            if b == a || !cur[b] {
                continue;
            }
            let mut t = cur.clone();
            t[b] = false;
            let m = self.max_admissible(&t);
            if m[a] {
                cur = m;
            }
        }
        cur
    }

    /// Localized `max_admissible`: `t` is a sorted conflict-free member list.
    /// Cost O(Σ_{c∈t} deg(c)) instead of O(n + |R|); scratch arrays are reused.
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

    /// Polynomial check `s ∈ el(a)` for an admissible sorted member list
    /// `s ∋ a`, with early exit: necessity propagation first (if it marks all
    /// of `s`, the answer is yes at O(deg) cost), then removal attempts for the
    /// unmarked members, stopping at the first one that keeps `a`.
    pub fn is_elementary_local(&self, s: &[u32], a: usize, necessity: bool, sc: &mut Scratch) -> bool {
        let a32 = a as u32;
        if necessity {
            self.mark_necessary(s, a, sc);
        }
        let mut ok = true;
        for (pos, &b) in s.iter().enumerate() {
            if b == a32 || sc.nec[b as usize] {
                continue;
            }
            let mut t = s.to_vec();
            t.remove(pos);
            if self.max_admissible_local(&t, sc).binary_search(&a32).is_ok() {
                ok = false;
                break;
            }
        }
        Self::clear_necessary(sc);
        ok
    }

    /// Localized shrink on a sorted member list (same result as `shrink`).
    /// With `necessity`, removal is only tried for arguments not marked by
    /// `mark_necessary` (re-propagated after every successful removal).
    pub fn shrink_local(&self, s: &[u32], a: usize, necessity: bool, sc: &mut Scratch) -> Vec<u32> {
        let a32 = a as u32;
        let mut cur = s.to_vec();
        if necessity {
            self.mark_necessary(&cur, a, sc);
        }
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
                if necessity {
                    Self::clear_necessary(sc);
                    self.mark_necessary(&cur, a, sc);
                }
            }
        }
        Self::clear_necessary(sc);
        cur
    }

    /// Polynomial-time check `s ∈ el_F(a)`.
    #[allow(dead_code)]
    pub fn is_elementary_of(&self, s: &[bool], a: usize) -> bool {
        s[a]
            && self.is_admissible(s)
            && (0..self.n).all(|b| {
                if b == a || !s[b] {
                    return true;
                }
                let mut t = s.to_vec();
                t[b] = false;
                !self.max_admissible(&t)[a]
            })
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

#[allow(dead_code)]
pub fn vec_to_mask(v: &[u32], n: usize) -> Vec<bool> {
    let mut m = vec![false; n];
    for &i in v {
        m[i as usize] = true;
    }
    m
}

#[cfg(test)]
mod tests {
    use super::*;

    /// F1 from the paper: a=0 b=1 c=2 d=3 e=4 f=5
    pub fn f1() -> Af {
        Af::new(6, [(1, 0), (2, 1), (3, 1), (2, 4), (4, 2), (3, 5), (5, 3), (5, 5)])
    }

    #[test]
    fn parse() {
        let af = Af::parse_iccma("p af 3\n# c\n1 2\n2 3\n3 3\n").unwrap();
        assert_eq!(af.n, 3);
        assert_eq!(af.out[0], vec![1]);
        assert_eq!(af.inc[2], vec![1, 2]);
    }

    #[test]
    fn f1_basics() {
        let af = f1();
        let acd = vec_to_mask(&[0, 2, 3], 6);
        assert!(af.is_admissible(&acd));
        assert!(!af.is_elementary_of(&acd, 0));
        let e = af.shrink(&acd, 0);
        assert!(af.is_elementary_of(&e, 0));
        assert!(af.is_elementary_of(&vec_to_mask(&[3], 6), 3));
    }
}

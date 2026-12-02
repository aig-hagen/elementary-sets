//! The elementary argumentation framework F^el of a complete el(F) (paper,
//! Def. "elaf"): the arguments are the sets of el(F), and S attacks S' iff
//! S^+ ∩ S' ≠ ∅. R^el is symmetric and irreflexive, so it is treated as an
//! undirected graph: `edges` counts unordered pairs, i.e. |R^el| / 2.
//!
//! - Degrees: per set S, the sets containing some argument of S^+, found via
//!   an inverted index argument → sets. The sets containing some attacker of
//!   S are collected too and must be the same (symmetry), else we fail.
//! - gr(F^el) = the isolated sets; their union is the ideal extension of F.
//! - Components without listing edges: an attack (z, y) of F makes every set
//!   containing z adjacent to every set containing y (complete bipartite), so
//!   if both sides are nonempty they all lie in one component.

use anyhow::{bail, Result};

use crate::af::Af;
use crate::stats::SizeStats;

pub struct ElAf {
    pub nodes: usize,
    /// unordered conflicting pairs = |R^el| / 2
    pub edges: u64,
    /// deg[k] = number of sets in conflict with set k (input order)
    pub deg: Vec<u32>,
    /// |∪ gr(F^el)| = |ideal(F)|
    pub ideal: usize,
    /// comp_sizes: size of every connected component, descending
    pub comp_sizes: Vec<usize>,
}

/// F^el of a complete el(F) (`sets` as from `analyze::parse_sets`).
pub fn elaf(af: &Af, sets: &[Vec<u32>]) -> Result<ElAf> {
    let mut by_arg: Vec<Vec<u32>> = vec![Vec::new(); af.n];
    for (k, e) in sets.iter().enumerate() {
        for &x in e {
            by_arg[x as usize].push(k as u32);
        }
    }

    let threads = std::thread::available_parallelism().map_or(1, |t| t.get()).min(sets.len().max(1));
    let by_arg = &by_arg;
    let work = move |t: usize| -> Result<Vec<(usize, u32)>> {
        // stamp[k] = 1 + current set if k is an out-neighbour; seen_in likewise
        let mut stamp = vec![0u32; sets.len()];
        let mut seen_in = vec![0u32; sets.len()];
        let mut res = Vec::new();
        for k in (t..sets.len()).step_by(threads) {
            let tag = k as u32 + 1;
            let mut deg = 0u32;
            for &x in &sets[k] {
                for &y in &af.out[x as usize] {
                    for &j in &by_arg[y as usize] {
                        if stamp[j as usize] != tag {
                            stamp[j as usize] = tag;
                            deg += 1;
                        }
                    }
                }
            }
            if stamp[k] == tag {
                bail!("set #{} attacks itself", k + 1);
            }
            let mut deg_in = 0u32;
            for &x in &sets[k] {
                for &z in &af.inc[x as usize] {
                    for &j in &by_arg[z as usize] {
                        if seen_in[j as usize] != tag {
                            seen_in[j as usize] = tag;
                            if stamp[j as usize] != tag {
                                bail!("set #{} is attacked by set #{} but does not attack it", k + 1, j + 1);
                            }
                            deg_in += 1;
                        }
                    }
                }
            }
            if deg_in != deg {
                bail!("set #{} attacks {deg} sets but is attacked by {deg_in}", k + 1);
            }
            res.push((k, deg));
        }
        Ok(res)
    };
    let parts: Vec<Result<Vec<(usize, u32)>>> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads).map(|t| s.spawn(move || work(t))).collect();
        hs.into_iter().map(|h| h.join().expect("elaf thread panicked")).collect()
    });
    let mut deg = vec![0u32; sets.len()];
    for p in parts {
        for (k, d) in p? {
            deg[k] = d;
        }
    }
    let sum: u64 = deg.iter().map(|&d| d as u64).sum();

    let mut in_ideal = vec![false; af.n];
    for (k, e) in sets.iter().enumerate() {
        if deg[k] == 0 {
            for &x in e {
                in_ideal[x as usize] = true;
            }
        }
    }

    // an attack (z, y) with both by_arg[z] and by_arg[y] nonempty joins both
    // lists into one class: join each list once, then link the two lists
    let mut uf = UnionFind::new(sets.len());
    let mut joined = vec![false; af.n];
    let mut join = |uf: &mut UnionFind, x: usize| {
        if !joined[x] {
            joined[x] = true;
            for &j in &by_arg[x][1..] {
                uf.union(by_arg[x][0], j);
            }
        }
    };
    for z in 0..af.n {
        if by_arg[z].is_empty() {
            continue;
        }
        for &y in &af.out[z] {
            let y = y as usize;
            if !by_arg[y].is_empty() {
                join(&mut uf, z);
                join(&mut uf, y);
                uf.union(by_arg[z][0], by_arg[y][0]);
            }
        }
    }
    let mut size = vec![0usize; sets.len()];
    for k in 0..sets.len() {
        size[uf.find(k as u32) as usize] += 1;
    }
    let mut comp_sizes: Vec<usize> = size.into_iter().filter(|&c| c > 0).collect();
    comp_sizes.sort_unstable_by(|a, b| b.cmp(a));

    Ok(ElAf {
        nodes: sets.len(),
        edges: sum / 2,
        deg,
        ideal: in_ideal.iter().filter(|&&b| b).count(),
        comp_sizes,
    })
}

impl ElAf {
    /// `elaf_*` fields for the stats line.
    pub fn fields(&self) -> String {
        let mut d = SizeStats::default();
        for &x in &self.deg {
            d.add(x as usize);
        }
        let n = self.nodes as f64;
        let density = if self.nodes > 1 { 2.0 * self.edges as f64 / (n * (n - 1.0)) } else { 0.0 };
        format!(
            "elaf_edges={} elaf_density={density:.6} {} elaf_isolated={} elaf_ideal={} \
             elaf_components={} elaf_components_nontrivial={} elaf_largest_component={}",
            self.edges,
            d.fields_named("elaf_deg"),
            self.deg.iter().filter(|&&x| x == 0).count(),
            self.ideal,
            self.comp_sizes.len(),
            self.comp_sizes.iter().filter(|&&c| c > 1).count(),
            self.comp_sizes.first().copied().unwrap_or(0),
        )
    }
}

struct UnionFind(Vec<u32>);
impl UnionFind {
    fn new(n: usize) -> Self {
        UnionFind((0..n as u32).collect())
    }
    fn find(&mut self, mut x: u32) -> u32 {
        while self.0[x as usize] != x {
            let p = self.0[self.0[x as usize] as usize];
            self.0[x as usize] = p;
            x = p;
        }
        x
    }
    fn union(&mut self, a: u32, b: u32) {
        let (a, b) = (self.find(a), self.find(b));
        if a != b {
            self.0[a.max(b) as usize] = a.min(b);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::brute::{el_af, random_af, Rng};

    /// Edges and components by the definition, over all pairs.
    fn naive(af: &Af, sets: &[Vec<u32>]) -> (Vec<u32>, u64, Vec<usize>) {
        let attacks = |s: &[u32], t: &[u32]| s.iter().any(|&x| af.out[x as usize].iter().any(|y| t.contains(y)));
        let m = sets.len();
        let mut deg = vec![0u32; m];
        let mut uf = UnionFind::new(m);
        let mut edges = 0;
        for i in 0..m {
            for j in 0..m {
                let (a, b) = (attacks(&sets[i], &sets[j]), attacks(&sets[j], &sets[i]));
                assert_eq!(a, b, "not symmetric");
                assert!(!(i == j && a), "reflexive");
                if a {
                    deg[i] += 1;
                    uf.union(i as u32, j as u32);
                    edges += (i < j) as u64;
                }
            }
        }
        let mut size = vec![0usize; m];
        for k in 0..m {
            size[uf.find(k as u32) as usize] += 1;
        }
        let mut cs: Vec<usize> = size.into_iter().filter(|&c| c > 0).collect();
        cs.sort_unstable_by(|a, b| b.cmp(a));
        (deg, edges, cs)
    }

    /// ideal(F) by brute force: the largest admissible set inside every
    /// preferred extension.
    fn ideal(af: &Af) -> usize {
        let n = af.n;
        let adm: Vec<u32> = (0u32..1 << n)
            .filter(|&m| af.is_admissible(&(0..n).map(|i| m >> i & 1 == 1).collect::<Vec<_>>()))
            .collect();
        let pr: Vec<u32> = adm.iter().copied().filter(|&m| !adm.iter().any(|&o| o != m && o & m == m)).collect();
        let all = pr.iter().fold(u32::MAX, |a, &p| a & p);
        adm.iter().filter(|&&m| m & all == m).map(|m| m.count_ones()).max().unwrap() as usize
    }

    #[test]
    fn f1_from_paper() {
        // a=0 b=1 c=2 d=3 e=4 f=5; el = {c}, {d}, {e}, {a,c}, {a,d}
        let af = Af::new(6, [(1, 0), (2, 1), (3, 1), (2, 4), (4, 2), (3, 5), (5, 3), (5, 5)]);
        let sets = vec![vec![2], vec![3], vec![4], vec![0, 2], vec![0, 3]];
        let g = elaf(&af, &sets).unwrap();
        assert_eq!(g.edges, 2);
        assert_eq!(g.deg, vec![1, 0, 2, 1, 0]);
        assert_eq!(g.ideal, 2); // {a, d}
        assert_eq!(g.comp_sizes, vec![3, 1, 1]);
    }

    #[test]
    fn matches_definition_on_random_afs() {
        let mut rng = Rng::new(31);
        for round in 0..1500 {
            let n = 1 + round % 12;
            let af = random_af(&mut rng, n, [0.1, 0.2, 0.3][round % 3]);
            let sets: Vec<Vec<u32>> = el_af(&af).into_iter().collect();
            let g = elaf(&af, &sets).unwrap();
            let (deg, edges, cs) = naive(&af, &sets);
            assert_eq!((&g.deg, g.edges, &g.comp_sizes), (&deg, edges, &cs), "af {af:?}");
            assert_eq!(g.ideal, ideal(&af), "af {af:?}");
        }
    }
}

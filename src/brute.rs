//! Brute-force oracle for tiny AFs (n ≤ ~16), used for testing.

use std::collections::BTreeSet;

use crate::af::Af;

/// All admissible sets as bitmasks.
fn admissible_masks(af: &Af) -> Vec<u32> {
    assert!(af.n <= 20);
    (0u32..(1 << af.n))
        .filter(|&m| {
            let s: Vec<bool> = (0..af.n).map(|i| m >> i & 1 == 1).collect();
            af.is_admissible(&s)
        })
        .collect()
}

fn to_vec(m: u32, n: usize) -> Vec<u32> {
    (0..n as u32).filter(|&i| m >> i & 1 == 1).collect()
}

/// `el_F(a)` by definition: ⊆-minimal admissible sets containing `a`.
pub fn el_arg(af: &Af, a: usize) -> BTreeSet<Vec<u32>> {
    let with_a: Vec<u32> = admissible_masks(af).into_iter().filter(|m| m >> a & 1 == 1).collect();
    with_a
        .iter()
        .filter(|&&m| !with_a.iter().any(|&m2| m2 != m && m2 & m == m2))
        .map(|&m| to_vec(m, af.n))
        .collect()
}

pub fn el_af(af: &Af) -> BTreeSet<Vec<u32>> {
    (0..af.n).flat_map(|a| el_arg(af, a)).collect()
}

/// Tiny xorshift PRNG so tests need no extra dependency.
pub struct Rng(u64);
impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1)
    }
    pub fn next_f64(&mut self) -> f64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as f64 / (1u64 << 53) as f64
    }
}

pub fn random_af(rng: &mut Rng, n: usize, p: f64) -> Af {
    let mut att = Vec::new();
    for i in 0..n {
        for j in 0..n {
            if rng.next_f64() < p {
                att.push((i as u32, j as u32));
            }
        }
    }
    Af::new(n, att)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::af::{vec_to_mask, Scratch};
    use crate::sat::{self, Options, Pre};

    /// all 64 combinations of the ablation flags
    fn all_options() -> Vec<Options> {
        (0..64)
            .map(|b: u32| Options {
                grounded: b & 1 != 0,
                see: b & 2 != 0,
                local_shrink: b & 4 != 0,
                necessity: b & 8 != 0,
                see_phase: b & 2 != 0, // only relevant with SEE
                free_hits: b & 16 != 0,
                single: b & 32 != 0,
                cadical_default: b % 5 == 0,
                ..Options::default()
            })
            .collect()
    }

    fn el_af_sat(af: &Af, opts: Options) -> BTreeSet<Vec<u32>> {
        let mut all = BTreeSet::new();
        sat::enumerate_af(af, &Pre::new(af, opts), false, |e| {
            assert!(all.insert(e.to_vec()), "duplicate in el(F)");
            true
        })
        .unwrap();
        all
    }

    #[test]
    fn paper_f1() {
        let af = Af::new(6, [(1, 0), (2, 1), (3, 1), (2, 4), (4, 2), (3, 5), (5, 3), (5, 5)]);
        let expect: BTreeSet<Vec<u32>> = [vec![0, 2], vec![0, 3]].into();
        assert_eq!(el_arg(&af, 0), expect);
        let expect_all: BTreeSet<Vec<u32>> =
            [vec![2], vec![3], vec![4], vec![0, 2], vec![0, 3]].into();
        for o in all_options() {
            assert_eq!(el_af_sat(&af, o), expect_all, "{o:?}");
        }
    }

    #[test]
    fn paper_f2() {
        // a=0 b=1 c=2 d=3 e=4
        let af = Af::new(5, [(0, 2), (1, 3), (2, 4), (3, 4)]);
        let expect: BTreeSet<Vec<u32>> = [vec![0], vec![1], vec![0, 1, 4]].into();
        for o in all_options() {
            assert_eq!(el_af_sat(&af, o), expect, "{o:?}");
        }
    }

    #[test]
    fn grounded_vs_fixpoint() {
        let mut rng = Rng::new(3);
        for round in 0..2000 {
            let n = 1 + round % 15;
            let af = random_af(&mut rng, n, [0.1, 0.2, 0.3][round % 3]);
            // naive least fixpoint of the characteristic function
            let mut g = vec![false; n];
            loop {
                let next: Vec<bool> = (0..n)
                    .map(|i| {
                        af.inc[i].iter().all(|&d| af.inc[d as usize].iter().any(|&e| g[e as usize]))
                    })
                    .collect();
                if next == g {
                    break;
                }
                g = next;
            }
            let attacked: Vec<bool> =
                (0..n).map(|i| af.inc[i].iter().any(|&d| g[d as usize])).collect();
            assert_eq!(af.grounded(), (g.clone(), attacked.clone()), "af {af:?}");
            // restricted to anc(a): equal on anc(a), false outside
            for a in 0..n {
                let anc = af.ancestors(a);
                let keep = |v: &[bool]| (0..n).map(|i| anc[i] && v[i]).collect::<Vec<_>>();
                assert_eq!(af.grounded_within(Some(&anc)), (keep(&g), keep(&attacked)), "af {af:?} a {a}");
            }
        }
    }

    /// DC-EL path: witness with grounded on anc(a) only, lucky on and off.
    #[test]
    fn dc_witness_local_grounded() {
        let mut rng = Rng::new(13);
        for round in 0..1000 {
            let n = 1 + round % 12;
            let af = random_af(&mut rng, n, [0.1, 0.2, 0.3][round % 3]);
            for a in 0..n {
                let el = el_arg(&af, a);
                let anc = af.ancestors(a);
                for cadical_default in [false, true] {
                    let opts = Options { cadical_default, ..Options::default() };
                    let pre = Pre::new_within(&af, opts, Some(&anc));
                    let (w, _) = sat::witness(&af, &pre, a).unwrap();
                    match w {
                        Some(e) => assert!(el.contains(&e), "af {af:?} a {a} w {e:?}"),
                        None => assert!(el.is_empty(), "af {af:?} a {a}"),
                    }
                }
            }
        }
    }

    #[test]
    fn local_shrink_matches_mask_shrink() {
        let mut rng = Rng::new(11);
        for round in 0..2000 {
            let n = 1 + round % 14;
            let af = random_af(&mut rng, n, [0.1, 0.2, 0.3][round % 3]);
            let mut sc = Scratch::new(n);
            // every admissible set and every member as target
            for m in 0u32..(1 << n) {
                let s: Vec<bool> = (0..n).map(|i| m >> i & 1 == 1).collect();
                if !af.is_admissible(&s) {
                    continue;
                }
                let sv = crate::af::mask_to_vec(&s);
                assert_eq!(af.max_admissible_local(&sv, &mut sc), sv);
                for &a in &sv {
                    let a = a as usize;
                    let want = crate::af::mask_to_vec(&af.shrink(&s, a));
                    for nec in [false, true] {
                        assert_eq!(af.shrink_local(&sv, a, nec, &mut sc), want, "af {af:?} s {sv:?} a {a} nec {nec}");
                    }
                    for nec in [false, true] {
                        assert_eq!(af.is_elementary_local(&sv, a, nec, &mut sc), af.is_elementary_of(&s, a));
                    }
                }
            }
        }
    }

    #[test]
    fn see_finds_credulous() {
        let mut rng = Rng::new(5);
        for round in 0..1000 {
            let n = 1 + round % 12;
            let af = random_af(&mut rng, n, [0.1, 0.2, 0.3][round % 3]);
            for grounded in [false, true] {
              for see_phase in [false, true] {
                let pre = Pre::new(&af, Options { grounded, see_phase, ..Options::default() });
                let (seed_of, sets, _) = sat::see_credulous(&af, &pre).unwrap();
                for a in 0..n {
                    let cred = !el_arg(&af, a).is_empty();
                    let found = pre.g_in[a] || seed_of[a].is_some();
                    assert_eq!(found, cred, "af {af:?} a {a}");
                    if let Some(k) = seed_of[a] {
                        assert!(af.is_admissible(&vec_to_mask(&sets[k], n)));
                        assert!(sets[k].contains(&(a as u32)));
                    }
                }
              }
            }
        }
    }

    #[test]
    fn random_af_level() {
        let mut rng = Rng::new(7);
        for round in 0..1000 {
            let af = random_af(&mut rng, 1 + round % 10, [0.15, 0.3][round % 2]);
            let expect = el_af(&af);
            for o in all_options() {
                assert_eq!(el_af_sat(&af, o), expect, "{o:?} af {af:?}");
            }
        }
    }

    #[test]
    fn random_vs_brute_force() {
        let mut rng = Rng::new(42);
        for round in 0..3000 {
            let n = 1 + round % 11;
            let p = [0.1, 0.2, 0.3, 0.5][round % 4];
            let af = random_af(&mut rng, n, p);
            for o in all_options() {
                let pre = Pre::new(&af, o);
                let mut sc = Scratch::new(n);
                for a in 0..n {
                    let expect = el_arg(&af, a);
                    let mut got = BTreeSet::new();
                    sat::enumerate_arg(&af, &pre, a, None, &[], &mut sc, |e| {
                        assert!(af.is_elementary_of(&vec_to_mask(&e, n), a));
                        assert!(got.insert(e), "duplicate set");
                        true
                    })
                    .unwrap();
                    assert_eq!(got, expect, "{o:?} round {round}, arg {a}, af {af:?}");
                }
            }
        }
    }
}

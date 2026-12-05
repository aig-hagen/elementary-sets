//! DS-PR without compiling el(F): the interleaved algorithm (Algorithm 2 of
//! `notes/ds-pr-direct`).
//!
//! `a` is not skeptically accepted iff some admissible `E ∌ a` attacks every
//! `S ∈ el_F(a)`. One incremental solver over anc(a) alternates
//!   line 3: an admissible `S ⊇ E ∪ {a}` (assumptions), shrunk to `S ∈ el_F(a)`
//!           that the candidate `E` does not attack → add `C_att(S)` for good;
//!   line 8: a candidate `E` (assumption `¬x_a`) attacking all sets so far.
//! The clauses `C_att(S)` never restrict line 3, as line 3 assumes all of the
//! current `E`, which satisfies them.
//!
//! - `NC` (see `Af::not_contained`) replaces `G⁺`: its members are fixed to
//!   false and left out of `C_att`, and `S⁻ ⊆ NC` decides YES at once.
//! - Before the loop, one call checks whether an admissible set attacks `a`.
//! - The candidate is closed to `cl(E)`; if `a ∈ cl(E)`, line 3 needs no call.
//!   (`a ∈ cl(E)⁺` cannot occur after the check whether some admissible set
//!   attacks `a`.)
//! - Shrink works on the part of the line-3 model that defends `a`.

use anyhow::Result;

use crate::af::{Af, Scratch, mask_to_vec};
use crate::ipasir::{Clause, Lit, Solver};
use crate::sat::{Pre, Stats, add_admissible};

/// How a DS-PR query was decided.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub enum Decided {
    #[default]
    Grounded,
    /// `a ∈ G⁺`
    GroundedAttacked,
    /// `a ∈ NC \ G⁺`: in no admissible set (an NC hit)
    NotContained,
    /// an admissible set attacks `a`
    AttacksQuery,
    /// `el_F(a) = ∅` found by the first line-3 call
    NoElementarySet,
    /// an elementary set with `S⁻ ⊆ NC` (an NC hit: `S⁻ ⊆ G⁺` would put
    /// `S` into `G`)
    Unattackable,
    /// line 8 UNSAT
    NoCandidate,
    /// line 3 UNSAT
    NoExtension,
}

impl Decided {
    pub fn name(self) -> &'static str {
        match self {
            Decided::Grounded => "grounded",
            Decided::GroundedAttacked => "grounded_attacked",
            Decided::NotContained => "nc",
            Decided::AttacksQuery => "attacks_query",
            Decided::NoElementarySet => "no_el",
            Decided::Unattackable => "unattackable",
            Decided::NoCandidate => "no_candidate",
            Decided::NoExtension => "no_extension",
        }
    }
}

/// Calls of one kind.
#[derive(Debug, Default, Clone, Copy)]
pub struct Calls {
    pub calls: u64,
    pub unsat: u64,
    pub time: f64,
    pub unsat_time: f64,
}

#[derive(Debug, Default)]
pub struct DirectStats {
    /// totals over all calls; shrink_time = time in `shrink_local`
    pub sat: Stats,
    /// the check whether an admissible set attacks `a`; line 3; line 8
    pub att_a: Calls,
    pub line3: Calls,
    pub line8: Calls,
    /// anc(a), grounded extension, NC and the encoding
    pub prep_time: f64,
    pub decided: Decided,
    /// |G⁺ ∩ anc(a)|
    pub g_attacked: usize,
    /// |NC \ G⁺| on anc(a) (before the attackers of a are added)
    pub nc_extra: usize,
    /// attackers of `a` outside NC, fixed to false after the check whether an
    /// admissible set attacks `a`
    pub att_a_units: usize,
    /// clauses `C_att(S)` added (= elementary sets found)
    pub refinements: u64,
    /// literals in these clauses, and the attackers left out because they are
    /// in G⁺, resp. in NC \ G⁺ (incl. the fixed attackers of `a`)
    pub catt_lits: u64,
    pub catt_drop_g: u64,
    pub catt_drop_nc: u64,
    /// candidates closed; those with `cl(E) ≠ E`; Σ |cl(E) \ E|
    pub closures: u64,
    pub closure_grew: u64,
    pub closure_added: u64,
    /// line-3 calls answered by the closure (`a ∈ cl(E)`)
    pub closure_skips: u64,
    /// Σ over rounds of |S| (line-3 model), |D| (defence core of S) and the
    /// size of the elementary set shrunk from D
    pub model_size: u64,
    pub core_size: u64,
    pub el_size: u64,
    /// time spent computing defence cores (not in `sat.shrink_time`)
    pub core_time: f64,
    /// rounds with D = S, and rounds where shrink removed nothing from D
    pub core_noop: u64,
    pub shrink_noop: u64,
    /// Σ |E| over line-8 models, and Σ assumptions over line-3 calls
    /// (|cl(E)| + 1, or 1 in the first round)
    pub cand_size: u64,
    pub line3_assumps: u64,
}

/// DS-PR: `None` if `a` is skeptically accepted wrt. preferred semantics, else
/// an admissible `E ⊆ anc(a)` with `a ∉ E` that attacks every elementary set
/// of `a` (no preferred extension containing `E` contains `a`).
pub fn skept_pr_direct(af: &Af, a: usize) -> Result<(Option<Vec<u32>>, DirectStats)> {
    let mut st = DirectStats::default();
    let t0 = std::time::Instant::now();
    let anc = af.ancestors(a);
    let args: Vec<usize> = (0..af.n).filter(|&i| anc[i]).collect();
    st.sat.anc_size = args.len();
    let (g_in, g_out) = af.grounded_within(Some(&anc));
    let g = mask_to_vec(&g_in);
    if g_in[a] {
        st.decided = Decided::Grounded;
        st.prep_time = t0.elapsed().as_secs_f64();
        return Ok((None, st));
    }
    let mut nc = af.not_contained(&args, &anc);
    st.g_attacked = args.iter().filter(|&&i| g_out[i]).count();
    st.nc_extra = args.iter().filter(|&&i| nc[i] && !g_out[i]).count();
    if nc[a] {
        // G ∌ a is admissible, and it attacks a if a ∈ G⁺; else el_F(a) = ∅
        st.decided = if g_out[a] {
            Decided::GroundedAttacked
        } else {
            Decided::NotContained
        };
        st.prep_time = t0.elapsed().as_secs_f64();
        return Ok((Some(g), st));
    }
    // NC in place of G⁺: fixed to false and no defenders in add_admissible
    let pre = Pre {
        g_in,
        g_out: nc.clone(),
        g_members: g.clone(),
    };

    let mut var_of = vec![u32::MAX; af.n];
    for (v, &i) in args.iter().enumerate() {
        var_of[i] = v as u32;
    }
    let x = |i: usize| Lit::positive(var_of[i]);
    let mut solver = Solver::new();
    let mut next_var = args.len() as u32;
    add_admissible(&mut solver, af, &pre, &args, |j| anc[j], x, &mut next_var)?;
    st.prep_time = t0.elapsed().as_secs_f64();

    #[derive(Clone, Copy)]
    enum Kind {
        AttA,
        Line3,
        Line8,
    }
    let solve =
        |solver: &mut Solver, assumps: &[Lit], kind: Kind, st: &mut DirectStats| -> Result<bool> {
            let ts = std::time::Instant::now();
            let sat = solver.solve(assumps)?;
            let t = ts.elapsed().as_secs_f64();
            let k = match kind {
                Kind::AttA => &mut st.att_a,
                Kind::Line3 => &mut st.line3,
                Kind::Line8 => &mut st.line8,
            };
            k.calls += 1;
            k.time += t;
            st.sat.sat_calls += 1;
            st.sat.sat_time += t;
            if !sat {
                k.unsat += 1;
                k.unsat_time += t;
                st.sat.unsat_time += t;
            }
            Ok(sat)
        };
    let model = |solver: &Solver| -> Vec<u32> {
        args.iter()
            .filter(|&&i| solver.val(x(i)))
            .map(|&i| i as u32)
            .collect()
    };

    // Some admissible set attacks a? C_att({a}) under an activation literal y.
    let att_a: Vec<usize> = af.inc[a]
        .iter()
        .map(|&b| b as usize)
        .filter(|&b| !nc[b])
        .collect();
    if !att_a.is_empty() {
        let y = Lit::positive(next_var);
        let mut cl: Clause = vec![!y];
        cl.extend(att_a.iter().map(|&b| x(b)));
        solver.add_clause(cl)?;
        if solve(&mut solver, &[y], Kind::AttA, &mut st)? {
            st.decided = Decided::AttacksQuery;
            return Ok((Some(model(&solver)), st));
        }
        // no attacker of a is in an admissible set
        st.att_a_units = att_a.len();
        solver.add_clause(vec![!y])?;
        for &b in &att_a {
            solver.add_clause(vec![!x(b)])?;
            nc[b] = true;
        }
    }

    let mut sc = Scratch::new(af.n);
    let mut core = Core::new(af.n);
    let mut mark = vec![false; af.n];
    // cl(E) of the current candidate (None before the first iteration)
    let mut cand: Option<Vec<u32>> = None;
    // an admissible S ⊇ cand ∪ {a} known without a call
    let mut known: Option<Vec<u32>> = None;
    loop {
        // line 3: extend the candidate by a
        let s = match known.take() {
            Some(s) => s,
            None => {
                let mut assumps = vec![x(a)];
                if let Some(c) = &cand {
                    assumps.extend(c.iter().map(|&i| x(i as usize)));
                }
                st.line3_assumps += assumps.len() as u64;
                if !solve(&mut solver, &assumps, Kind::Line3, &mut st)? {
                    return Ok(match cand {
                        None => {
                            st.decided = Decided::NoElementarySet;
                            (Some(Vec::new()), st)
                        }
                        Some(c) => {
                            st.decided = Decided::NoExtension;
                            (Some(c), st)
                        }
                    });
                }
                model(&solver)
            }
        };
        let ts = std::time::Instant::now();
        let d = core.defence_core(af, &s, a);
        st.core_time += ts.elapsed().as_secs_f64();
        let ts = std::time::Instant::now();
        let el = af.shrink_local(&d, a, &mut sc);
        st.sat.shrink_time += ts.elapsed().as_secs_f64();
        st.model_size += s.len() as u64;
        st.core_size += d.len() as u64;
        st.el_size += el.len() as u64;
        st.core_noop += (d.len() == s.len()) as u64;
        st.shrink_noop += (el.len() == d.len()) as u64;

        // C_att(el): attackers of el outside NC
        let mut cl: Clause = Vec::new();
        for &c in &el {
            for &b in &af.inc[c as usize] {
                let b = b as usize;
                if mark[b] {
                    continue;
                }
                mark[b] = true;
                if g_out[b] {
                    st.catt_drop_g += 1;
                } else if nc[b] {
                    st.catt_drop_nc += 1;
                } else {
                    cl.push(x(b));
                }
            }
        }
        for &c in &el {
            for &b in &af.inc[c as usize] {
                mark[b as usize] = false;
            }
        }
        if cl.is_empty() {
            // no admissible set attacks el
            st.decided = Decided::Unattackable;
            return Ok((None, st));
        }
        st.catt_lits += cl.len() as u64;
        solver.add_clause(cl)?;
        st.refinements += 1;

        // line 8: a candidate attacking every elementary set so far
        if !solve(&mut solver, &[!x(a)], Kind::Line8, &mut st)? {
            st.decided = Decided::NoCandidate;
            return Ok((None, st));
        }
        let e = model(&solver);
        st.cand_size += e.len() as u64;
        let (cl_in, cl_att) = af.closure(&e, &args, &anc);
        let c: Vec<u32> = args
            .iter()
            .filter(|&&i| cl_in[i])
            .map(|&i| i as u32)
            .collect();
        st.closures += 1;
        if c.len() > e.len() {
            st.closure_grew += 1;
            st.closure_added += (c.len() - e.len()) as u64;
        }
        if cl_in[a] {
            // cl(E) is an admissible superset of E ∪ {a}: the model of line 3
            st.closure_skips += 1;
            known = Some(c.clone());
        }
        // a ∈ cl(E)⁺ cannot happen: cl(E) is admissible, so the check before
        // the loop would have found it (no admissible set attacks a)
        debug_assert!(!cl_att[a]);
        cand = Some(c);
    }
}

/// Scratch for `defence_core`.
struct Core {
    in_s: Vec<bool>,
    in_d: Vec<bool>,
}

impl Core {
    fn new(n: usize) -> Self {
        Core {
            in_s: vec![false; n],
            in_d: vec![false; n],
        }
    }

    /// The least `D ⊆ s` with `a ∈ D` and `s ∩ d⁻ ⊆ D` for every `c ∈ D` and
    /// `d ∈ c⁻`: the members of `s` that take part in defending `a`.
    /// Admissible if `s` is; sorted. Cost O(Σ_{c∈D} deg).
    fn defence_core(&mut self, af: &Af, s: &[u32], a: usize) -> Vec<u32> {
        for &c in s {
            self.in_s[c as usize] = true;
        }
        let mut d = vec![a as u32];
        self.in_d[a] = true;
        let mut i = 0;
        while i < d.len() {
            let c = d[i] as usize;
            i += 1;
            for &att in &af.inc[c] {
                for &e in &af.inc[att as usize] {
                    let e = e as usize;
                    if self.in_s[e] && !self.in_d[e] {
                        self.in_d[e] = true;
                        d.push(e as u32);
                    }
                }
            }
        }
        for &c in s {
            self.in_s[c as usize] = false;
        }
        for &c in &d {
            self.in_d[c as usize] = false;
        }
        d.sort_unstable();
        d
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::brute::{self, Rng};

    /// The answer, and for NO an admissible E without a that no admissible
    /// superset containing a extends.
    #[test]
    fn vs_brute_force() {
        let mut rng = Rng::new(29);
        let (mut yes, mut no) = (0, 0);
        let mut how = std::collections::BTreeMap::new();
        for round in 0..3000 {
            let n = 1 + round % 12;
            let af = brute::random_af(&mut rng, n, [0.1, 0.15, 0.2, 0.3, 0.5][round % 5]);
            let ad = brute::admissible_masks(&af);
            for a in 0..n {
                let (e, st) = skept_pr_direct(&af, a).unwrap();
                *how.entry(st.decided.name()).or_insert(0) += 1;
                match e {
                    None => {
                        assert!(brute::skept_pr(&af, a), "af {af:?} a {a} {:?}", st.decided);
                        yes += 1;
                    }
                    Some(e) => {
                        assert!(!brute::skept_pr(&af, a), "af {af:?} a {a} {:?}", st.decided);
                        let m = e.iter().fold(0u32, |m, &i| m | 1 << i);
                        assert!(ad.contains(&m), "not admissible: af {af:?} a {a} e {e:?}");
                        assert!(
                            !ad.iter().any(|&m2| m2 & m == m && m2 >> a & 1 == 1),
                            "af {af:?} a {a} e {e:?} {:?}",
                            st.decided
                        );
                        no += 1;
                    }
                }
                // every elementary set found is new: at most |el_F(a)| refinements
                assert!(
                    st.refinements as usize <= brute::el_arg(&af, a).len(),
                    "af {af:?} a {a}"
                );
            }
        }
        assert!(yes > 1000 && no > 1000, "yes {yes} no {no}");
        // the loop itself is exercised
        for k in ["no_candidate", "no_extension"] {
            assert!(how.get(k).copied().unwrap_or(0) > 0, "{how:?}");
        }
    }

    /// Larger, sparser AFs, where the loop runs for more rounds.
    #[test]
    fn loop_vs_brute_force() {
        let mut rng = Rng::new(41);
        let mut how = std::collections::BTreeMap::new();
        for round in 0..400 {
            let n = 10 + round % 5;
            let af = brute::random_af(&mut rng, n, [0.08, 0.1, 0.12, 0.15][round % 4]);
            for a in 0..n {
                let (e, st) = skept_pr_direct(&af, a).unwrap();
                *how.entry(st.decided.name()).or_insert(0) += 1;
                assert_eq!(
                    e.is_none(),
                    brute::skept_pr(&af, a),
                    "af {af:?} a {a} {:?}",
                    st.decided
                );
            }
        }
        assert!(how.get("no_extension").copied().unwrap_or(0) > 0, "{how:?}");
    }

    /// NC contains G⁺ and no member is in an admissible set.
    #[test]
    fn not_contained_sound() {
        let mut rng = Rng::new(31);
        for round in 0..2000 {
            let n = 1 + round % 12;
            let af = brute::random_af(&mut rng, n, [0.1, 0.2, 0.3][round % 3]);
            let all: Vec<usize> = (0..n).collect();
            let scope = vec![true; n];
            let nc = af.not_contained(&all, &scope);
            let (_, g_out) = af.grounded_within(None);
            let ad = brute::admissible_masks(&af);
            for b in 0..n {
                assert!(!g_out[b] || nc[b], "af {af:?} b {b}");
                if nc[b] {
                    assert!(!ad.iter().any(|&m| m >> b & 1 == 1), "af {af:?} b {b}");
                }
            }
        }
    }

    /// cl(E) is the least complete extension containing an admissible E.
    #[test]
    fn closure_complete() {
        let mut rng = Rng::new(37);
        for round in 0..500 {
            let n = 1 + round % 10;
            let af = brute::random_af(&mut rng, n, [0.1, 0.2, 0.3][round % 3]);
            let all: Vec<usize> = (0..n).collect();
            let scope = vec![true; n];
            let defends = |m: u32, c: usize| {
                af.inc[c]
                    .iter()
                    .all(|&d| af.inc[d as usize].iter().any(|&e| m >> e & 1 == 1))
            };
            for &m in &brute::admissible_masks(&af) {
                let e: Vec<u32> = (0..n as u32).filter(|&i| m >> i & 1 == 1).collect();
                let (cl_in, cl_att) = af.closure(&e, &all, &scope);
                let c = (0..n).filter(|&i| cl_in[i]).fold(0u32, |c, i| c | 1 << i);
                // contains E, is complete
                assert_eq!(c & m, m);
                assert!(
                    (0..n).all(|i| (c >> i & 1 == 1) == defends(c, i)),
                    "af {af:?} e {e:?}"
                );
                for i in 0..n {
                    assert_eq!(cl_att[i], af.inc[i].iter().any(|&d| c >> d & 1 == 1));
                }
            }
        }
    }
}

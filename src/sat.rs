//! SAT-based enumeration of elementary sets.
//!
//! For a target `a`: encode "admissible ∧ a ∈ S" over `anc(a)`, then loop
//!   SAT → shrink (poly-time) → output → block all supersets.
//! For el(F), one solver serves all targets, see `enumerate_af`.
//!
//! - Grounded extension `G`: arguments attacked by `G` are in no admissible
//!   set (fixed to false); `G` is an admissible seed for its members.
//! - A seed `S ∋ a` gives the first elementary set `shrink(S ∩ anc(a))` without
//!   a SAT call (`S ∩ anc(a)` is admissible since `anc(a)` is unattacked).
//! - Shrinking works on the members of `S` only and skips arguments that are
//!   provably necessary (see `Af::shrink_local`).
//! - The defence clauses use helper variables "d is attacked" where that saves
//!   literals (see `add_admissible`).

use std::collections::{HashMap, HashSet};

use anyhow::Result;
use crate::af::{mask_to_vec, Af, Scratch};
use crate::ipasir::{Clause, Lit, Solver};

/// Per-AF preprocessing shared by all targets.
pub struct Pre {
    pub g_in: Vec<bool>,
    pub g_out: Vec<bool>,
    pub g_members: Vec<u32>,
}

impl Pre {
    pub fn new(af: &Af) -> Self {
        Self::new_within(af, None)
    }

    /// Like `new`, with the grounded extension computed on `scope` only (a set
    /// closed under attackers); valid for targets whose ancestors lie in `scope`.
    pub fn new_within(af: &Af, scope: Option<&[bool]>) -> Self {
        let (g_in, g_out) = af.grounded_within(scope);
        let g_members = mask_to_vec(&g_in);
        Pre { g_in, g_out, g_members }
    }
}

#[derive(Debug, Default, Clone)]
pub struct Stats {
    pub sat_calls: u64,
    pub anc_size: usize,
    /// targets decided or seeded by the grounded extension
    pub grounded_hits: u64,
    /// el(F): sets produced by a target's search that were already known
    pub rediscovered: u64,
    /// time spent in SAT calls / shrinks
    pub sat_time: f64,
    /// part of sat_time spent in calls that answered UNSAT
    pub unsat_time: f64,
    pub shrink_time: f64,
}

/// Add the admissibility encoding over `scope` (an unattacked set: every
/// attacker of a member of scope is in scope). `x(i)` is the variable of `i`;
/// helper variables are taken from `next_var` upwards.
///
/// Defence of `i` against an attacker `d` needs `∨_{e→d} x_e`. `d` may get a
/// helper `att_d` with `att_d → ∨_{e→d} x_e`, and the defence clauses become
/// `¬x_i ∨ att_d` (one direction suffices, as in the in/out encoding of
/// Besnard & Doutre). The helper is used only where it saves literals: `k`
/// defence clauses against `d` with `l` defenders cost `k(1 + l)` literals
/// directly and `(1 + l) + 2k` with the helper.
pub(crate) fn add_admissible(
    solver: &mut Solver,
    af: &Af,
    pre: &Pre,
    args: &[usize],
    in_scope: impl Fn(usize) -> bool,
    x: impl Fn(usize) -> Lit,
    next_var: &mut u32,
) -> Result<()> {
    // attackers of d that may be in S
    let defenders = |d: usize| af.inc[d].iter().map(|&e| e as usize).filter(|&e| !pre.g_out[e]);
    // k[d] = number of defence clauses against d (candidates d attacks)
    let mut k: HashMap<u32, u64> = HashMap::new();
    for &i in args {
        if !pre.g_out[i] {
            for &d in &af.inc[i] {
                *k.entry(d).or_default() += 1;
            }
        }
    }
    let mut ds: Vec<(u32, u64)> = k.into_iter().collect();
    ds.sort_unstable(); // deterministic variable numbering
    // att[d]: helper variable of d, if d gets one
    let mut att: HashMap<u32, Lit> = HashMap::new();
    for (d, k) in ds {
        let l = defenders(d as usize).count() as u64;
        if k * (1 + l) > (1 + l) + 2 * k {
            let y = Lit::positive(*next_var);
            *next_var += 1;
            let mut cl: Clause = vec![!y];
            for e in defenders(d as usize) {
                cl.push(x(e));
            }
            solver.add_clause(cl)?;
            att.insert(d, y);
        }
    }
    for &i in args {
        if pre.g_out[i] {
            // attacked by the grounded extension: never in an admissible set
            solver.add_clause(vec![!x(i)])?;
            continue;
        }
        for &j in &af.out[i] {
            let j = j as usize;
            if !in_scope(j) || pre.g_out[j] {
                continue;
            }
            // conflict-freeness (self-attack gives the unit ¬x_i)
            solver.add_clause(vec![!x(i), !x(j)])?;
        }
        // defence: for every attacker d of i, some member attacks d
        for &d in &af.inc[i] {
            let mut cl: Clause = vec![!x(i)];
            match att.get(&d) {
                Some(&y) => cl.push(y),
                None => {
                    for e in defenders(d as usize) {
                        cl.push(x(e));
                    }
                }
            }
            solver.add_clause(cl)?;
        }
    }
    Ok(())
}

/// Enumerate `el_F(a)`. Calls `emit` for each elementary set (sorted, 0-based);
/// `emit` returns `false` to stop early.
pub fn enumerate_arg(
    af: &Af,
    pre: &Pre,
    a: usize,
    sc: &mut Scratch,
    mut emit: impl FnMut(Vec<u32>) -> bool,
) -> Result<Stats> {
    let mut stats = Stats::default();
    if pre.g_out[a] {
        stats.grounded_hits = 1;
        return Ok(stats); // not credulously accepted
    }
    let anc = af.ancestors(a);
    stats.anc_size = anc.iter().filter(|&&b| b).count();

    // a member of G: G ∩ anc(a) is an admissible seed
    let first = pre.g_in[a].then(|| {
        stats.grounded_hits = 1;
        let s: Vec<u32> = pre.g_members.iter().copied().filter(|&i| anc[i as usize]).collect();
        af.shrink_local(&s, a, sc)
    });
    if let Some(e) = &first {
        if !emit(e.clone()) {
            return Ok(stats);
        }
    }

    // Local variable numbering over anc(a).
    let mut var_of = vec![u32::MAX; af.n];
    let mut args = Vec::with_capacity(stats.anc_size);
    for i in 0..af.n {
        if anc[i] {
            var_of[i] = args.len() as u32;
            args.push(i);
        }
    }
    let x = |i: usize| Lit::positive(var_of[i]);

    let mut solver = Solver::new();
    let mut next_var = args.len() as u32;
    add_admissible(&mut solver, af, pre, &args, |j| anc[j], x, &mut next_var)?;
    solver.add_clause(vec![x(a)])?;
    if let Some(e) = &first {
        solver.add_clause(e.iter().map(|&i| !x(i as usize)).collect())?;
    }

    loop {
        stats.sat_calls += 1;
        let ts = std::time::Instant::now();
        let sat = solver.solve(&[])?;
        stats.sat_time += ts.elapsed().as_secs_f64();
        if !sat {
            stats.unsat_time += ts.elapsed().as_secs_f64();
            break;
        }
        let mut s = Vec::new();
        for &i in &args {
            if solver.val(x(i)) {
                s.push(i as u32);
            }
        }
        let ts = std::time::Instant::now();
        let ev = af.shrink_local(&s, a, sc);
        stats.shrink_time += ts.elapsed().as_secs_f64();
        // block E and all its supersets
        solver.add_clause(ev.iter().map(|&i| !x(i as usize)).collect())?;
        if !emit(ev) {
            break;
        }
    }
    Ok(stats)
}

/// Skeptical acceptance of `a` wrt. preferred semantics from elementary sets.
///
/// `a` is not skeptically accepted iff some admissible `E` attacks every
/// `S ∈ el_F(a)` (`E` extends to a preferred extension, which then contains no
/// `S ∈ el_F(a)` and hence not `a`; conversely a preferred `P ∌ a` conflicts
/// with, and so attacks, every `S ∈ el_F(a)`). One SAT call on
/// `Ψ_ad ∧ ¬x_a ∧ ⋀_S ∨_{b ∈ S⁻} x_b` over `anc` = anc(a).
///
/// `sets` must contain el_F(a) and lie in `anc`; supersets of members of
/// el_F(a) only add implied clauses. `pre` must be valid on `anc`. Returns
/// `None` if `a` is skeptically accepted, else such an `E` (within `anc`).
pub fn skept_pr(af: &Af, pre: &Pre, a: usize, anc: &[bool], sets: &[Vec<u32>]) -> Result<(Option<Vec<u32>>, Stats)> {
    let mut stats = Stats::default();
    stats.anc_size = anc.iter().filter(|&&b| b).count();
    if sets.is_empty() {
        // not credulously accepted: E = ∅
        return Ok((Some(Vec::new()), stats));
    }

    // attack clauses over arguments of F: S⁻ without arguments attacked by G
    let mut clauses: Vec<Vec<u32>> = Vec::with_capacity(sets.len());
    let mut mark = vec![false; af.n];
    for s in sets {
        let mut cl = Vec::new();
        for &c in s {
            for &b in &af.inc[c as usize] {
                if !mark[b as usize] && !pre.g_out[b as usize] {
                    mark[b as usize] = true;
                    cl.push(b);
                }
            }
        }
        for &b in &cl {
            mark[b as usize] = false;
        }
        if cl.is_empty() {
            // S cannot be attacked by an admissible set: a is in every preferred extension
            return Ok((None, stats));
        }
        clauses.push(cl);
    }

    let mut var_of = vec![u32::MAX; af.n];
    let mut args = Vec::with_capacity(stats.anc_size);
    for i in 0..af.n {
        if anc[i] {
            var_of[i] = args.len() as u32;
            args.push(i);
        }
    }
    let x = |i: usize| Lit::positive(var_of[i]);
    let mut solver = Solver::new();
    let mut next_var = args.len() as u32;
    add_admissible(&mut solver, af, pre, &args, |j| anc[j], x, &mut next_var)?;
    solver.add_clause(vec![!x(a)])?;
    for cl in &clauses {
        solver.add_clause(cl.iter().map(|&b| x(b as usize)).collect())?;
    }

    stats.sat_calls = 1;
    let ts = std::time::Instant::now();
    let sat = solver.solve(&[])?;
    stats.sat_time = ts.elapsed().as_secs_f64();
    if !sat {
        stats.unsat_time = stats.sat_time;
        return Ok((None, stats));
    }
    let e = args.iter().filter(|&&i| solver.val(x(i))).map(|&i| i as u32).collect();
    Ok((Some(e), stats))
}

/// One elementary set of `a`, if `a` is credulously accepted.
pub fn witness(af: &Af, pre: &Pre, a: usize) -> Result<(Option<Vec<u32>>, Stats)> {
    let mut w = None;
    let mut sc = Scratch::new(af.n);
    let st = enumerate_arg(af, pre, a, &mut sc, |e| {
        w = Some(e);
        false
    })?;
    Ok((w, st))
}

/// Enumerate `el(F)` (deduplicated): `emit` sees each set once.
///
/// One solver for all targets; the solver picks a target via `∨_a t_a`,
/// `t_a → x_a`. A found set `E` is blocked for all its members by
/// `(¬y_E ∨ ∨_{e∈E} ¬x_e)` and `(¬t_c ∨ y_E)` for `c ∈ E` ("no superset of E
/// for targets in E" — sound, as a strict superset of the admissible set `E`
/// is not elementary for any `c ∈ E`, and `E` is already output). For a model
/// with `t_a`, `S` contains no known set containing `a`, so
/// `shrink(S ∩ anc(a), a)` is new. UNSAT: every elementary set is known (and
/// every non-credulous argument rejected).
pub fn enumerate_af(af: &Af, pre: &Pre, mut emit: impl FnMut(&[u32]) -> bool) -> Result<Stats> {
    let n = af.n;
    let mut total = Stats::default();
    let mut known: HashSet<Vec<u32>> = HashSet::new();
    let mut sc = Scratch::new(n);
    let x = |i: usize| Lit::positive(i as u32);
    let t = |i: usize| Lit::positive((n + i) as u32);
    let mut next_var = (2 * n) as u32;

    let all: Vec<usize> = (0..n).collect();
    let mut solver = Solver::new();
    add_admissible(&mut solver, af, pre, &all, |_| true, x, &mut next_var)?;
    let mut some_target: Clause = Vec::new();
    for a in 0..n {
        if pre.g_out[a] {
            solver.add_clause(vec![!t(a)])?;
        } else {
            solver.add_clause(vec![!t(a), x(a)])?;
            some_target.push(t(a));
        }
    }
    solver.add_clause(some_target)?;

    // register a set: output if new and block it for all its members;
    // returns false if `emit` asks to stop
    let mut register = |e: Vec<u32>, solver: &mut Solver, total: &mut Stats| -> Result<bool> {
        if known.contains(&e) {
            total.rediscovered += 1;
            return Ok(true);
        }
        if !emit(&e) {
            return Ok(false);
        }
        let y = Lit::positive(next_var);
        next_var += 1;
        let mut cl: Clause = vec![!y];
        for &i in &e {
            cl.push(!x(i as usize));
        }
        solver.add_clause(cl)?;
        for &c in &e {
            solver.add_clause(vec![!t(c as usize), y])?;
        }
        known.insert(e);
        Ok(true)
    };

    // grounded seeds: free first set for every member of G
    for a in 0..n {
        if pre.g_in[a] {
            total.grounded_hits += 1;
            let anc = af.ancestors(a);
            let s: Vec<u32> = pre.g_members.iter().copied().filter(|&i| anc[i as usize]).collect();
            let ts = std::time::Instant::now();
            let e = af.shrink_local(&s, a, &mut sc);
            total.shrink_time += ts.elapsed().as_secs_f64();
            if !register(e, &mut solver, &mut total)? {
                return Ok(total);
            }
        }
    }

    loop {
        total.sat_calls += 1;
        let ts = std::time::Instant::now();
        let sat = solver.solve(&[])?;
        total.sat_time += ts.elapsed().as_secs_f64();
        if !sat {
            total.unsat_time += ts.elapsed().as_secs_f64();
            return Ok(total);
        }
        let mut s = Vec::new();
        let mut targets = Vec::new();
        for i in 0..n {
            if solver.val(x(i)) {
                s.push(i as u32);
            }
            if solver.val(t(i)) {
                targets.push(i);
            }
        }
        for a in targets {
            let anc = af.ancestors(a);
            let sa: Vec<u32> = s.iter().copied().filter(|&i| anc[i as usize]).collect();
            let ts = std::time::Instant::now();
            let e = af.shrink_local(&sa, a, &mut sc);
            total.shrink_time += ts.elapsed().as_secs_f64();
            if !register(e, &mut solver, &mut total)? {
                return Ok(total);
            }
        }
    }
}

//! SAT-based enumeration of elementary sets.
//!
//! For a target `a`: encode "admissible ∧ a ∈ S" over `anc(a)`, then loop
//!   SAT → shrink (poly-time) → output → block all supersets.
//!
//! Techniques (see `Options`):
//! - grounded: arguments attacked by the grounded extension `G` are in no
//!   admissible set (fixed to false); `G` is an admissible seed for its members.
//! - single (el(F) only): one solver for all targets, see `single_loop`.
//!   Otherwise SEE, then one solver per credulous target.
//! - see (per-target el(F)): selective extension enumeration (SEE) of Bengel,
//!   Thimm, Cerutti, Vallati, "Algorithms for computing the set of acceptable
//!   arguments", IJAR 185 (2025), Alg. 3, over admissible sets: each SAT call
//!   requires an admissible set containing an unvisited argument; the final
//!   UNSAT rejects the rest. Each SEE extension seeds its members.
//! - see_phase: within SEE, prefer `true` as decision phase for unvisited
//!   arguments.
//! - free_hits (per-target el(F)): for each found `E ∈ el(a)` and each
//!   not-yet-processed member `b`, check `E ∈ el(b)`; if so, `E` is blocked in
//!   `b`'s solver before its first SAT call.
//! - local_shrink: shrink works on the members of `S` only.
//! - necessity: within the local shrink, skip removal attempts for arguments
//!   that are provably necessary (unique-defender propagation from `a`).
//! - attacked_vars: helper variables for "d is attacked" in the defence
//!   clauses (see `add_admissible`).
//! - cadical_default: keep CaDiCaL's defaults (otherwise `lucky=0`).
//!
//! A seed `S ∋ a` gives the first elementary set `shrink(S ∩ anc(a))` without a
//! SAT call (`S ∩ anc(a)` is admissible since `anc(a)` is unattacked).

use std::collections::HashMap;
use std::rc::Rc;

use anyhow::Result;
use rustsat::solvers::{PhaseLit, Solve, SolveIncremental, SolverResult};
use rustsat::types::{Clause, Lit, TernaryVal};
use rustsat_cadical::CaDiCaL;

use crate::af::{mask_to_vec, Af, Scratch};

#[derive(Debug, Clone, Copy)]
pub struct Options {
    pub grounded: bool,
    pub see: bool,
    pub local_shrink: bool,
    /// necessity propagation inside the local shrink
    pub necessity: bool,
    /// SEE: prefer `true` as decision phase for unvisited arguments
    pub see_phase: bool,
    /// el(F), per-target phase: check found sets for later members and
    /// pre-block them
    pub free_hits: bool,
    /// el(F): single loop (one solver, target chosen by the solver) instead
    /// of SEE + one solver per target
    pub single: bool,
    /// keep CaDiCaL's default options (otherwise: lucky=0)
    pub cadical_default: bool,
    /// DC-EL: compute the grounded extension on anc(q) only
    pub dc_local_grounded: bool,
    /// DC-EL: keep CaDiCaL's lucky phases
    pub dc_lucky: bool,
    /// helper variables "d is attacked" in the defence clauses (see `add_admissible`)
    pub attacked_vars: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            grounded: true,
            see: true,
            local_shrink: true,
            necessity: true,
            see_phase: true,
            free_hits: true,
            single: true,
            cadical_default: false,
            dc_local_grounded: true,
            dc_lucky: true,
            attacked_vars: true,
        }
    }
}

/// Per-AF preprocessing shared by all targets.
pub struct Pre {
    pub opts: Options,
    pub g_in: Vec<bool>,
    pub g_out: Vec<bool>,
    pub g_members: Vec<u32>,
}

impl Pre {
    pub fn new(af: &Af, opts: Options) -> Self {
        Self::new_within(af, opts, None)
    }

    /// Like `new`, with the grounded extension computed on `scope` only (a set
    /// closed under attackers); valid for targets whose ancestors lie in `scope`.
    pub fn new_within(af: &Af, opts: Options, scope: Option<&[bool]>) -> Self {
        let (g_in, g_out) = if opts.grounded {
            af.grounded_within(scope)
        } else {
            (vec![false; af.n], vec![false; af.n])
        };
        let g_members = mask_to_vec(&g_in);
        Pre { opts, g_in, g_out, g_members }
    }
}

#[derive(Debug, Default, Clone)]
pub struct Stats {
    pub sat_calls: u64,
    pub anc_size: usize,
    /// targets decided or seeded by the grounded extension
    pub grounded_hits: u64,
    /// SAT calls of SEE (included in sat_calls)
    pub see_calls: u64,
    /// wall time of the SEE pass in seconds
    pub see_time: f64,
    /// number of credulously accepted arguments (el(F) with SEE only)
    pub credulous: Option<usize>,
    /// el(F): sets produced by a target's search (seed or SAT) that were already known
    pub rediscovered: u64,
    /// el(F): free hits (found sets that are also elementary for a later member)
    pub free_hits: u64,
    /// time spent in SAT calls / shrinks of the target loops / free-hit derivation
    pub sat_time: f64,
    /// part of sat_time spent in calls that answered UNSAT
    pub unsat_time: f64,
    pub shrink_time: f64,
    pub free_time: f64,
}

impl Stats {
    fn add(&mut self, o: &Stats) {
        self.sat_calls += o.sat_calls;
        self.grounded_hits += o.grounded_hits;
        self.see_calls += o.see_calls;
        self.sat_time += o.sat_time;
        self.unsat_time += o.unsat_time;
        self.shrink_time += o.shrink_time;
    }
}

/// Shrink an admissible set (sorted members) containing `a`, as configured.
fn shrink(af: &Af, pre: &Pre, s: &[u32], a: usize, sc: &mut Scratch) -> Vec<u32> {
    if pre.opts.local_shrink {
        af.shrink_local(s, a, pre.opts.necessity, sc)
    } else {
        let mut m = vec![false; af.n];
        for &i in s {
            m[i as usize] = true;
        }
        mask_to_vec(&af.shrink(&m, a))
    }
}

/// A fresh CaDiCaL instance; unless `cadical_default`, with `lucky=0`.
fn new_solver(opts: &Options) -> Result<CaDiCaL<'static, 'static>> {
    let mut solver = CaDiCaL::default();
    if !opts.cadical_default {
        solver.set_option("lucky", 0)?;
    }
    Ok(solver)
}

/// Add the admissibility encoding over `scope` (an unattacked set: every
/// attacker of a member of scope is in scope). `x(i)` is the variable of `i`;
/// helper variables are taken from `next_var` upwards.
///
/// Defence of `i` against an attacker `d` needs `∨_{e→d} x_e`. With
/// `attacked_vars`, `d` gets a helper `att_d` with `att_d → ∨_{e→d} x_e`, and
/// the defence clauses become `¬x_i ∨ att_d` (one direction suffices, as in the
/// in/out encoding of Besnard & Doutre). The helper is used only where it
/// saves literals: `k` defence clauses against `d` with `l` defenders cost
/// `k(1 + l)` literals directly and `(1 + l) + 2k` with the helper.
fn add_admissible(
    solver: &mut CaDiCaL,
    af: &Af,
    pre: &Pre,
    args: &[usize],
    in_scope: impl Fn(usize) -> bool,
    x: impl Fn(usize) -> Lit,
    next_var: &mut u32,
) -> Result<()> {
    // attackers of d that may be in S
    let defenders = |d: usize| af.inc[d].iter().map(|&e| e as usize).filter(|&e| !pre.g_out[e]);
    // att[d]: helper variable of d, if d gets one
    let mut att: HashMap<u32, Lit> = HashMap::new();
    if pre.opts.attacked_vars {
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
        for (d, k) in ds {
            let l = defenders(d as usize).count() as u64;
            if k * (1 + l) > (1 + l) + 2 * k {
                let y = Lit::positive(*next_var);
                *next_var += 1;
                let mut cl: Clause = [!y].into_iter().collect();
                for e in defenders(d as usize) {
                    cl.add(x(e));
                }
                solver.add_clause(cl)?;
                att.insert(d, y);
            }
        }
    }
    for &i in args {
        if pre.g_out[i] {
            // attacked by the grounded extension: never in an admissible set
            solver.add_clause([!x(i)].into_iter().collect())?;
            continue;
        }
        for &j in &af.out[i] {
            let j = j as usize;
            if !in_scope(j) || pre.g_out[j] {
                continue;
            }
            // conflict-freeness (self-attack gives the unit ¬x_i)
            solver.add_clause([!x(i), !x(j)].into_iter().collect())?;
        }
        // defence: for every attacker d of i, some member attacks d
        for &d in &af.inc[i] {
            let mut cl: Clause = [!x(i)].into_iter().collect();
            match att.get(&d) {
                Some(&y) => cl.add(y),
                None => {
                    for e in defenders(d as usize) {
                        cl.add(x(e));
                    }
                }
            }
            solver.add_clause(cl)?;
        }
    }
    Ok(())
}

/// Enumerate `el_F(a)`. Calls `emit` for each elementary set (sorted, 0-based);
/// `emit` returns `false` to stop early. `seed` is an optional admissible set
/// (sorted) containing `a`.
pub fn enumerate_arg(
    af: &Af,
    pre: &Pre,
    a: usize,
    seed: Option<&[u32]>,
    preblock: &[Rc<[u32]>],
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
    let verbose = std::env::var_os("EL_VERBOSE").is_some();
    let t0 = std::time::Instant::now();

    let seed = match seed {
        Some(s) => Some(s),
        None if pre.g_in[a] => {
            stats.grounded_hits = 1;
            Some(pre.g_members.as_slice())
        }
        None => None,
    };
    let first = seed.map(|s| {
        let s: Vec<u32> = s.iter().copied().filter(|&i| anc[i as usize]).collect();
        debug_assert!(s.binary_search(&(a as u32)).is_ok());
        let e = shrink(af, pre, &s, a, sc);
        if verbose {
            eprintln!("[{:.3}s] seed {} -> {}", t0.elapsed().as_secs_f64(), s.len(), e.len());
        }
        e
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

    let mut solver = new_solver(&pre.opts)?;
    let mut next_var = args.len() as u32;
    add_admissible(&mut solver, af, pre, &args, |j| anc[j], x, &mut next_var)?;
    solver.add_clause([x(a)].into_iter().collect())?;
    // known sets of el(a) (free hits): block them and their supersets
    for e in preblock {
        debug_assert!(e.iter().all(|&i| anc[i as usize]));
        solver.add_clause(e.iter().map(|&i| !x(i as usize)).collect())?;
    }
    if let Some(e) = &first {
        solver.add_clause(e.iter().map(|&i| !x(i as usize)).collect())?;
    }

    loop {
        stats.sat_calls += 1;
        let ts = std::time::Instant::now();
        let res = solver.solve()?;
        stats.sat_time += ts.elapsed().as_secs_f64();
        if res == SolverResult::Unsat {
            stats.unsat_time += ts.elapsed().as_secs_f64();
        }
        if verbose {
            eprintln!("[{:.3}s] sat call {} -> {:?}", t0.elapsed().as_secs_f64(), stats.sat_calls, res);
        }
        match res {
            SolverResult::Sat => {}
            SolverResult::Unsat => break,
            SolverResult::Interrupted => anyhow::bail!("solver interrupted"),
        }
        let mut s = Vec::new();
        for &i in &args {
            if solver.lit_val(x(i))? == TernaryVal::True {
                s.push(i as u32);
            }
        }
        let ts = std::time::Instant::now();
        let ev = shrink(af, pre, &s, a, sc);
        stats.shrink_time += ts.elapsed().as_secs_f64();
        if verbose {
            eprintln!("[{:.3}s] shrunk {} -> {}", t0.elapsed().as_secs_f64(), s.len(), ev.len());
        }
        // block E and all its supersets
        solver.add_clause(ev.iter().map(|&i| !x(i as usize)).collect())?;
        if !emit(ev) {
            break;
        }
    }
    Ok(stats)
}

/// One elementary set of `a`, if `a` is credulously accepted.
pub fn witness(af: &Af, pre: &Pre, a: usize) -> Result<(Option<Vec<u32>>, Stats)> {
    let mut w = None;
    let mut sc = Scratch::new(af.n);
    let st = enumerate_arg(af, pre, a, None, &[], &mut sc, |e| {
        w = Some(e);
        false
    })?;
    Ok((w, st))
}

/// SEE (selective extension enumeration, Bengel et al. 2025, Alg. 3) over
/// admissible sets: find all credulously accepted arguments. `D` is the set of
/// unvisited arguments. Returns, per argument, the index of an SEE extension
/// containing it (None = rejected or in G, which seeds itself), the
/// extensions, and the number of SAT calls.
pub fn see_credulous(af: &Af, pre: &Pre) -> Result<(Vec<Option<usize>>, Vec<Vec<u32>>, u64)> {
    let n = af.n;
    let all: Vec<usize> = (0..n).collect();
    let mut solver = new_solver(&pre.opts)?;
    let x = |i: usize| Lit::positive(i as u32);
    let mut next_var = n as u32;
    add_admissible(&mut solver, af, pre, &all, |_| true, x, &mut next_var)?;
    let mut seed_of = vec![None; n];
    let mut sets: Vec<Vec<u32>> = Vec::new();
    // D: unvisited arguments (G and G⁺ are already decided)
    let mut d: Vec<usize> = (0..n).filter(|&i| !pre.g_in[i] && !pre.g_out[i]).collect();
    // prefer `true` for unvisited arguments, so each model covers more of D
    if pre.opts.see_phase {
        for &i in &d {
            solver.phase_lit(x(i))?;
        }
    }
    let mut calls = 0u64;
    while !d.is_empty() {
        // fresh activation literal for this round's clause ∨_{b∈D} x_b
        let act = Lit::positive(next_var);
        next_var += 1;
        let mut cl: Clause = [!act].into_iter().collect();
        for &b in &d {
            cl.add(x(b));
        }
        solver.add_clause(cl)?;
        calls += 1;
        let res = solver.solve_assumps(&[act])?;
        match res {
            SolverResult::Sat => {}
            SolverResult::Unsat => break, // all remaining unvisited are rejected
            SolverResult::Interrupted => anyhow::bail!("solver interrupted"),
        }
        // read the model before adding clauses (that resets the solver state)
        let mut s = Vec::new();
        for i in 0..n {
            if solver.lit_val(x(i))? == TernaryVal::True {
                s.push(i as u32);
            }
        }
        solver.add_clause([!act].into_iter().collect())?; // retire the round's clause
        let idx = sets.len();
        for &i in &s {
            if seed_of[i as usize].is_none() && !pre.g_in[i as usize] {
                seed_of[i as usize] = Some(idx);
            }
        }
        if pre.opts.see_phase {
            for &b in &d {
                if seed_of[b].is_some() {
                    solver.unphase_var(x(b).var())?; // visited: back to default phase
                }
            }
        }
        sets.push(s);
        d.retain(|&b| seed_of[b].is_none());
    }
    Ok((seed_of, sets, calls))
}

/// Set store for el(F): each elementary set is stored once.
#[derive(Default)]
struct Store {
    sets: Vec<Rc<[u32]>>,
    ids: HashMap<Rc<[u32]>, u32>,
    /// free hits already derived from this set
    derived: Vec<bool>,
}

impl Store {
    /// Returns the id of `e` and whether it is new.
    fn intern(&mut self, e: Vec<u32>) -> (u32, bool) {
        if let Some(&id) = self.ids.get(e.as_slice()) {
            return (id, false);
        }
        let id = self.sets.len() as u32;
        let rc: Rc<[u32]> = e.into();
        self.ids.insert(rc.clone(), id);
        self.sets.push(rc);
        self.derived.push(false);
        (id, true)
    }
}

/// Enumerate `el(F)` (deduplicated): `emit` sees each set once.
///
/// With `single`, run the single loop; otherwise SEE + one solver per target.
/// With `see_only`, run only the SEE pass of the per-target mode (dev).
pub fn enumerate_af(
    af: &Af,
    pre: &Pre,
    see_only: bool,
    mut emit: impl FnMut(&[u32]) -> bool,
) -> Result<Stats> {
    let mut total = Stats::default();
    let mut store = Store::default();
    if pre.opts.single && !see_only {
        single_loop(af, pre, &mut store, &mut total, &mut emit)?;
    } else {
        per_target(af, pre, &mut store, &mut total, see_only, &mut emit)?;
    }
    Ok(total)
}

/// Single loop: one solver; the solver picks a target via `∨_a t_a`,
/// `t_a → x_a`. A found set `E` is blocked for all its members by
/// `(¬y_E ∨ ∨_{e∈E} ¬x_e)` and `(¬t_c ∨ y_E)` for `c ∈ E` ("no superset of E
/// for targets in E" — sound, as a strict superset of the admissible set `E`
/// is not elementary for any `c ∈ E`, and `E` is already output). For a model
/// with `t_a`, `S` contains no known set containing `a`, so
/// `shrink(S ∩ anc(a), a)` is new. UNSAT: every elementary set is known (and
/// every non-credulous argument rejected, as in SEE).
fn single_loop(
    af: &Af,
    pre: &Pre,
    store: &mut Store,
    total: &mut Stats,
    emit: &mut impl FnMut(&[u32]) -> bool,
) -> Result<()> {
    let n = af.n;
    let mut sc = Scratch::new(n);
    let x = |i: usize| Lit::positive(i as u32);
    let t = |i: usize| Lit::positive((n + i) as u32);
    let mut next_var = (2 * n) as u32;

    let all: Vec<usize> = (0..n).collect();
    let mut solver = new_solver(&pre.opts)?;
    add_admissible(&mut solver, af, pre, &all, |_| true, x, &mut next_var)?;
    let mut some_target: Clause = Clause::new();
    for a in 0..n {
        if pre.g_out[a] {
            solver.add_clause([!t(a)].into_iter().collect())?;
        } else {
            solver.add_clause([!t(a), x(a)].into_iter().collect())?;
            some_target.add(t(a));
        }
        solver.phase_lit(!t(a))?;
    }
    solver.add_clause(some_target)?;

    // register a set: output if new and block it for all its members;
    // returns false if `emit` asks to stop
    let mut register = |e: Vec<u32>, solver: &mut CaDiCaL, total: &mut Stats| -> Result<bool> {
        let (id, new) = store.intern(e);
        if !new {
            total.rediscovered += 1;
            return Ok(true);
        }
        let e = store.sets[id as usize].clone();
        if !emit(&e) {
            return Ok(false);
        }
        let y = Lit::positive(next_var);
        next_var += 1;
        solver.phase_lit(!y)?;
        let mut cl: Clause = [!y].into_iter().collect();
        for &i in e.iter() {
            cl.add(!x(i as usize));
        }
        solver.add_clause(cl)?;
        for &c in e.iter() {
            solver.add_clause([!t(c as usize), y].into_iter().collect())?;
        }
        Ok(true)
    };

    // grounded seeds: free first set for every member of G
    for a in 0..n {
        if pre.g_in[a] {
            total.grounded_hits += 1;
            let anc = af.ancestors(a);
            let s: Vec<u32> = pre.g_members.iter().copied().filter(|&i| anc[i as usize]).collect();
            let ts = std::time::Instant::now();
            let e = shrink(af, pre, &s, a, &mut sc);
            total.shrink_time += ts.elapsed().as_secs_f64();
            if !register(e, &mut solver, total)? {
                return Ok(());
            }
        }
    }

    loop {
        total.sat_calls += 1;
        let ts = std::time::Instant::now();
        let res = solver.solve()?;
        total.sat_time += ts.elapsed().as_secs_f64();
        match res {
            SolverResult::Sat => {}
            SolverResult::Unsat => {
                total.unsat_time += ts.elapsed().as_secs_f64();
                return Ok(());
            }
            SolverResult::Interrupted => anyhow::bail!("solver interrupted"),
        }
        let mut s = Vec::new();
        let mut targets = Vec::new();
        for i in 0..n {
            if solver.lit_val(x(i))? == TernaryVal::True {
                s.push(i as u32);
            }
            if solver.lit_val(t(i))? == TernaryVal::True {
                targets.push(i);
            }
        }
        for a in targets {
            let anc = af.ancestors(a);
            let sa: Vec<u32> = s.iter().copied().filter(|&i| anc[i as usize]).collect();
            let ts = std::time::Instant::now();
            let e = shrink(af, pre, &sa, a, &mut sc);
            total.shrink_time += ts.elapsed().as_secs_f64();
            if !register(e, &mut solver, total)? {
                return Ok(());
            }
        }
    }
}

/// Per-target mode: SEE, then one solver per credulous target (with free hits).
fn per_target(
    af: &Af,
    pre: &Pre,
    store: &mut Store,
    total: &mut Stats,
    see_only: bool,
    emit: &mut impl FnMut(&[u32]) -> bool,
) -> Result<()> {
    let n = af.n;
    let free = pre.opts.free_hits;
    let mut sc = Scratch::new(n);
    let mut sc_free = Scratch::new(n);
    // known[b] = ids of sets to pre-block for b
    let mut known: Vec<Vec<u32>> = vec![Vec::new(); n];
    let mut processed = vec![false; n];
    let see = if pre.opts.see {
        let t = std::time::Instant::now();
        let (seed_of, sets, calls) = see_credulous(af, pre)?;
        total.see_time = t.elapsed().as_secs_f64();
        total.sat_calls += calls;
        total.see_calls = calls;
        total.credulous = Some(
            (0..n).filter(|&i| pre.g_in[i] || seed_of[i].is_some()).count(),
        );
        if see_only {
            return Ok(());
        }
        Some((seed_of, sets))
    } else {
        None
    };
    for a in 0..n {
        let seed: Option<&[u32]> = match &see {
            Some((seed_of, sets)) => match seed_of[a] {
                Some(k) => Some(sets[k].as_slice()),
                None if pre.g_in[a] => None, // seeded by G inside enumerate_arg
                None => continue,            // not credulously accepted
            },
            None => None,
        };
        processed[a] = true;
        let preblock: Vec<Rc<[u32]>> = {
            let mut ids = std::mem::take(&mut known[a]);
            ids.sort_unstable();
            ids.dedup();
            ids.iter().map(|&i| store.sets[i as usize].clone()).collect()
        };
        let mut stop = false;
        let (mut rediscovered, mut free_hits, mut free_time) = (0u64, 0u64, 0f64);
        let st = enumerate_arg(af, pre, a, seed, &preblock, &mut sc, |e| {
            let (id, new) = store.intern(e);
            if new {
                if !emit(&store.sets[id as usize]) {
                    stop = true;
                    return false;
                }
            } else {
                rediscovered += 1;
            }
            if free && !store.derived[id as usize] {
                let tf = std::time::Instant::now();
                store.derived[id as usize] = true;
                let e = store.sets[id as usize].clone();
                for &b in e.iter() {
                    let b = b as usize;
                    if b == a || processed[b] {
                        continue;
                    }
                    // exact free hit: block E for b if E ∈ el(b)
                    let nec = pre.opts.local_shrink && pre.opts.necessity;
                    if af.is_elementary_local(&e, b, nec, &mut sc_free) {
                        free_hits += 1;
                        known[b].push(id);
                    }
                }
                free_time += tf.elapsed().as_secs_f64();
            }
            true
        })?;
        total.add(&st);
        total.rediscovered += rediscovered;
        total.free_hits += free_hits;
        total.free_time += free_time;
        if stop {
            break;
        }
    }
    Ok(())
}

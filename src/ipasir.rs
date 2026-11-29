//! Minimal binding to a SAT solver through the standard IPASIR interface
//! (`ipasir.h`). The library is chosen at build time (see `build.rs`).

use std::ffi::{c_char, c_int, c_void, CStr};
use std::ops::Not;

use anyhow::{bail, Result};

unsafe extern "C" {
    fn ipasir_signature() -> *const c_char;
    fn ipasir_init() -> *mut c_void;
    fn ipasir_release(solver: *mut c_void);
    fn ipasir_add(solver: *mut c_void, lit_or_zero: i32);
    fn ipasir_assume(solver: *mut c_void, lit: i32);
    fn ipasir_solve(solver: *mut c_void) -> c_int;
    fn ipasir_val(solver: *mut c_void, lit: i32) -> i32;
}

/// Name and version of the linked solver.
pub fn signature() -> String {
    // SAFETY: IPASIR returns a static, NUL-terminated string.
    unsafe { CStr::from_ptr(ipasir_signature()) }.to_string_lossy().into_owned()
}

/// A literal in DIMACS form (variable `v` ≥ 0 is `v + 1`, negation flips the sign).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Lit(i32);

impl Lit {
    pub fn positive(var: u32) -> Lit {
        Lit(var as i32 + 1)
    }
}

impl Not for Lit {
    type Output = Lit;
    fn not(self) -> Lit {
        Lit(-self.0)
    }
}

pub type Clause = Vec<Lit>;

pub struct Solver(*mut c_void);

impl Solver {
    pub fn new() -> Solver {
        // SAFETY: plain constructor; released in `drop`.
        Solver(unsafe { ipasir_init() })
    }

    pub fn add_clause(&mut self, cl: Clause) -> Result<()> {
        // SAFETY: `self.0` is a live solver; literals are non-zero.
        unsafe {
            for l in cl {
                ipasir_add(self.0, l.0);
            }
            ipasir_add(self.0, 0);
        }
        Ok(())
    }

    /// `true` = SAT, `false` = UNSAT; the assumptions hold for this call only.
    pub fn solve(&mut self, assumps: &[Lit]) -> Result<bool> {
        // SAFETY: `self.0` is a live solver.
        let res = unsafe {
            for l in assumps {
                ipasir_assume(self.0, l.0);
            }
            ipasir_solve(self.0)
        };
        match res {
            10 => Ok(true),
            20 => Ok(false),
            r => bail!("SAT solver returned {r} (interrupted)"),
        }
    }

    /// Whether `l` is true in the last model (only valid right after a SAT
    /// answer, before clauses are added).
    pub fn val(&self, l: Lit) -> bool {
        // SAFETY: `self.0` is a live solver in the SAT state.
        unsafe { ipasir_val(self.0, l.0) > 0 }
    }
}

impl Drop for Solver {
    fn drop(&mut self) {
        // SAFETY: released once.
        unsafe { ipasir_release(self.0) }
    }
}

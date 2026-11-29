//! Links the SAT solver: a static library with the IPASIR interface.
//!
//! `IPASIR_LIB` is the path to the library (e.g. `.../libcadical.a`). Without
//! it, `cadical/build/libcadical.a` (made by `scripts/build_cadical.sh`) is used.
//! `IPASIR_CXX_LIB` is the C++ runtime to link (default `stdc++`, empty: none).

use std::env;
use std::path::PathBuf;

fn main() {
    println!("cargo:rerun-if-env-changed=IPASIR_LIB");
    println!("cargo:rerun-if-env-changed=IPASIR_CXX_LIB");
    let lib = match env::var_os("IPASIR_LIB") {
        Some(p) => PathBuf::from(p),
        None => PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("cadical/build/libcadical.a"),
    };
    if !lib.is_file() {
        panic!(
            "IPASIR library {} not found: run scripts/build_cadical.sh, \
             or set IPASIR_LIB to a static IPASIR library",
            lib.display()
        );
    }
    println!("cargo:rerun-if-changed={}", lib.display());
    let dir = lib.parent().unwrap();
    let name = lib.file_name().unwrap().to_str().unwrap();
    let name = name.strip_prefix("lib").unwrap_or(name);
    let name = name.strip_suffix(".a").unwrap_or(name);
    println!("cargo:rustc-link-search=native={}", dir.display());
    println!("cargo:rustc-link-lib=static={name}");
    let cxx = env::var("IPASIR_CXX_LIB").unwrap_or_else(|_| "stdc++".into());
    if !cxx.is_empty() {
        println!("cargo:rustc-link-lib={cxx}");
    }
}

[![License: GPL3.0](https://img.shields.io/badge/License-GPL3-blue.svg)](https://opensource.org/license/gpl-3-0)

# elementary-sets - A SAT-based Solver for Elementary Sets in Abstract Argumentation

**elementary-sets** computes the *elementary sets* of an abstract argumentation framework: the ⊆-minimal admissible sets that contain a given argument. It decides whether an argument has an elementary set (and returns one as a witness), and enumerates or counts the elementary sets of a single argument or of the whole framework.

This repository accompanies the paper *Minimal Sufficient Explanations as Elementary Sets in Abstract Argumentation Frameworks*.

The solver is built on an incremental SAT encoding of admissibility. It talks to the SAT solver only through the standard [IPASIR](https://github.com/biotomas/ipasir) interface. We use [CaDiCaL](https://github.com/arminbiere/cadical) 3.1.0, but any solver with an IPASIR library can be linked in.

## Build process

You need a Rust toolchain (1.85 or newer, edition 2024) and a C++ compiler. First build CaDiCaL (downloaded into `cadical/`), then the solver:

```
scripts/build_cadical.sh
cargo build --release
```

To use another SAT solver, point `IPASIR_LIB` to its static IPASIR library, e.g. `IPASIR_LIB=/path/to/libcadical.a cargo build --release`. The C++ runtime `stdc++` is linked as well; set `IPASIR_CXX_LIB` to change that (empty for none). `--version` prints the linked solver.

The binary can be found under `target/release/elementary-sets`.

## Features

Supported problems: [DC-EL, EE-EL, CE-EL]

Supported file-formats: [.i23] (ICCMA'23 `p af n` format)

The command-line interface follows the ICCMA conventions:

```
elementary-sets -p <task> -f <file> [-a <argument>]

  DC-EL  -a q   YES and a witness line "w <elementary set of q>", or NO
  EE-EL [-a q]  one "w ..." line per elementary set of q, or of the whole AF without -a
  CE-EL [-a q]  the number of elementary sets of q, or of the whole AF without -a

Options:
  --help, -h      Prints a help message with all options.
  --version       Prints name, version and authors.
  --problems      Prints the supported problems.
  --stats         Prints solver statistics (set sizes, SAT calls, ...) to stderr.
  -fo <format>    Accepted for ICCMA compatibility and ignored.
```

Use `--help` for further information.

Example usage: to enumerate all elementary sets of an AF, use

```
  ./elementary-sets -p EE-EL -f <file in i23 format>
```

Sets are printed as soon as they are found, so a run that is stopped early still leaves the sets found so far.

created by Lars Bengel and Matthias Thimm

[![License: GPL3.0](https://img.shields.io/badge/License-GPL3-blue.svg)](https://opensource.org/license/gpl-3-0)

# elementary-sets - A SAT-based Solver for Elementary Sets in Abstract Argumentation

**elementary-sets** computes the *elementary sets* of an abstract argumentation framework: the ⊆-minimal admissible sets that contain a given argument. It decides whether an argument has an elementary set (and returns one as a witness), and enumerates or counts the elementary sets of a single argument or of the whole framework.

The solver is built on an incremental SAT encoding of admissibility. It talks to the SAT solver only through the standard [IPASIR](https://github.com/biotomas/ipasir) interface. We use [CaDiCaL](https://github.com/arminbiere/cadical) 3.1.0, but any solver with an IPASIR library can be linked in. Each model is shrunk to a minimal set in polynomial time, and found sets are blocked for all their members at once.

This repository accompanies the paper *Minimal Sufficient Explanations as Elementary Sets in Abstract Argumentation Frameworks*.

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

### Techniques and ablation flags

All techniques are on by default. Each flag switches one off.

| flag | technique |
|---|---|
| `--no-grounded` | Grounded extension: arguments attacked by it are fixed to false, and its members seed the search. |
| `--no-single-loop` | One solver for all targets when enumerating the whole AF. Selector variables let the solver pick the target, and each set is blocked for all its members at once. Without it: SEE (see below), then one solver per credulously accepted argument. |
| `--no-see` | Per-target mode only: SEE (selective extension enumeration, Bengel et al., IJAR 2025), so one final UNSAT call rejects all remaining arguments. |
| `--no-free-hits` | Per-target mode only: a set found for one argument is checked for its other members and blocked there up front. |
| `--no-local-shrink` | Shrinking works only on the members of the current set, not on the whole AF. |
| `--no-necessity` | Skip removal attempts for arguments that are provably necessary. |
| `--no-attacked-vars` | No helper variables for "is attacked" in the defence clauses of the admissibility encoding. |
| `--no-dc-local-grounded` | DC-EL only: compute the grounded extension on the whole AF instead of only on the ancestors of the query argument. |

## Tests

```
cargo test --release
```

The tests compare the solver against a brute-force implementation on random AFs.

## Reproducing the experiments

The experiments run on the [ICCMA'25](https://argumentationcompetition.org/2025/) benchmark set. The resulting data is in [`results/paper/`](results/paper/).

- `scripts/collect_ee.py` turns the EE-EL outputs of a benchmark run into one CSV row per instance, and checks every set found. It reads the output layout of our benchmarking tool.
- `scripts/analyze_exp1.py` computes the summary statistics from that CSV.
- `scripts/analyze_dc_el.py` computes the runtime table (RT, #TO, PAR-2, #VBS) and the cactus plot for DC-EL vs. mu-toksia from `results/paper/dc-el.csv` (plot needs matplotlib).

created by Lars Bengel and Matthias Thimm

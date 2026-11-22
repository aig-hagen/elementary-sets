//! ICCMA'25-style command-line interface.
//!
//!   elementary-sets [--version]              → name/version/author
//!   elementary-sets --help                   → usage
//!   elementary-sets --problems               → supported problems
//!   elementary-sets -p DC-EL -f F.af -a q    → YES + "w <elementary set of q>" | NO
//!   elementary-sets -p EE-EL -f F.af [-a q]  → one "w ..." line per elementary set
//!                                              (of q with -a, of F otherwise)
//!   elementary-sets -p CE-EL -f F.af [-a q]  → number of elementary sets
//!   elementary-sets --analyze OUT -f F.af [--complete] → stats line for the EE-EL output OUT
//!                                              (el(F), possibly partial; see analyze.rs)
//!
//! `-fo <format>` is accepted and ignored (only the ICCMA `af` format is read).
//! Add `--stats` for statistics on stderr. Nothing but the answer goes to stdout.
//! Ablation flags: `--no-grounded`, `--no-see`, `--no-local-shrink`, `--no-necessity`,
//! `--no-see-phase`, `--no-free-hits`,
//! `--no-single-loop`, `--cadical-default`, `--no-attacked-vars`,
//! DC-EL only: `--no-dc-local-grounded`, `--no-dc-lucky`.

mod af;
mod analyze;
#[cfg(test)]
mod brute;
mod sat;
mod stats;

use std::io::{BufWriter, Write};
use std::path::Path;
use std::time::Instant;

use anyhow::{bail, Context, Result};

use af::Af;

const PROBLEMS: &[&str] = &["DC-EL", "EE-EL", "CE-EL"];

const HELP: &str = "\
Usage: elementary-sets -p <task> -f <file> [-a <argument>] [options]

Tasks:
  DC-EL  -a <arg>    YES and a witness line \"w <elementary set of arg>\", or NO
  EE-EL  [-a <arg>]  one \"w ...\" line per elementary set (of arg, or of the whole AF)
  CE-EL  [-a <arg>]  number of elementary sets (of arg, or of the whole AF)

  <file>  AF in ICCMA'23 format (p af n); arguments are numbered 1..n

Options:
  --help, -h         Print this help message.
  --version          Print name, version and authors.
  --problems         Print the supported tasks.
  --stats            Print solver statistics to stderr.
  -fo <format>       Accepted for ICCMA compatibility and ignored.

Ablation flags (all techniques are on by default):
  --no-grounded           no grounded-extension preprocessing
  --no-single-loop        el(F): one solver per target instead of one for all
  --no-see                per-target: no selective extension enumeration (SEE)
  --no-see-phase          per-target: no phase hint during SEE
  --no-free-hits          per-target: no reuse of sets across their members
  --no-local-shrink       shrink on the whole AF, not just the current set
  --no-necessity          no skipping of provably necessary arguments
  --no-attacked-vars      no helper variables for attacked arguments
  --cadical-default       CaDiCaL default options (otherwise lucky=0)
  --no-dc-local-grounded  DC-EL: grounded extension on the whole AF, not anc(arg)
  --no-dc-lucky           DC-EL: lucky=0 as for the other tasks
";

struct Opts {
    problem: String,
    file: String,
    query: Option<usize>, // 1-based as given
    stats: bool,
    see_only: bool,
    solver: sat::Options,
}

fn parse_opts(args: &[String]) -> Result<Opts> {
    let (mut p, mut f, mut a, mut stats, mut see_only) = (None, None, None, false, false);
    let mut solver = sat::Options::default();
    let mut it = args.iter();
    while let Some(s) = it.next() {
        match s.as_str() {
            "-p" => p = Some(it.next().context("-p needs a value")?.clone()),
            "-f" => f = Some(it.next().context("-f needs a value")?.clone()),
            "-fo" => {
                it.next().context("-fo needs a value")?;
            }
            "-a" => a = Some(it.next().context("-a needs a value")?.trim().parse::<usize>()?),
            "--stats" => stats = true,
            "--see-only" => see_only = true, // dev: stop el(F) after the SEE pass
            "--no-grounded" => solver.grounded = false,
            "--no-see" => solver.see = false,
            "--no-local-shrink" => solver.local_shrink = false,
            "--no-necessity" => solver.necessity = false,
            "--no-see-phase" => solver.see_phase = false,
            "--no-free-hits" => solver.free_hits = false,
            "--no-single-loop" => solver.single = false,
            "--cadical-default" => solver.cadical_default = true,
            "--no-dc-local-grounded" => solver.dc_local_grounded = false,
            "--no-dc-lucky" => solver.dc_lucky = false,
            "--no-attacked-vars" => solver.attacked_vars = false,
            other => bail!("unknown option '{other}'"),
        }
    }
    let problem = p.context("missing -p")?;
    if !PROBLEMS.contains(&problem.as_str()) {
        bail!("unsupported problem '{problem}'");
    }
    if problem.starts_with("DC") && a.is_none() {
        bail!("{problem} needs -a");
    }
    if problem == "DC-EL" && solver.dc_lucky {
        solver.cadical_default = true;
    }
    Ok(Opts { problem, file: f.context("missing -f")?, query: a, stats, see_only, solver })
}

fn write_set(w: &mut impl Write, e: &[u32]) -> std::io::Result<()> {
    write!(w, "w")?;
    for i in e {
        write!(w, " {}", i + 1)?;
    }
    writeln!(w)
}

fn run(o: Opts) -> Result<()> {
    let t0 = Instant::now();
    let af = Af::from_file(Path::new(&o.file))?;
    let t_parse = t0.elapsed().as_secs_f64();
    let q = match o.query {
        Some(a) if a == 0 || a > af.n => bail!("argument {a} out of range 1..={}", af.n),
        Some(a) => Some(a - 1),
        None => None,
    };
    let pre = match q {
        // DC-EL only looks at anc(q), which is closed under attackers
        Some(a) if o.problem == "DC-EL" && o.solver.dc_local_grounded => {
            sat::Pre::new_within(&af, o.solver, Some(&af.ancestors(a)))
        }
        _ => sat::Pre::new(&af, o.solver),
    };
    let stdout = std::io::stdout();
    let mut w = BufWriter::new(stdout.lock());
    let enumerate = o.problem == "EE-EL";

    let mut sizes = stats::SizeStats::default();
    let mut io_err: std::io::Result<()> = Ok(());
    let mut on_set = |e: &[u32], w: &mut BufWriter<_>| {
        sizes.add(e.len());
        if enumerate && io_err.is_ok() {
            // flush per set so partial output survives a timeout
            io_err = write_set(w, e).and_then(|_| w.flush());
        }
        io_err.is_ok()
    };

    let st = match (o.problem.as_str(), q) {
        ("DC-EL", Some(a)) => {
            let (wit, st) = sat::witness(&af, &pre, a)?;
            match &wit {
                Some(e) => {
                    writeln!(w, "YES")?;
                    write_set(&mut w, e)?;
                    on_set(e, &mut w);
                }
                None => writeln!(w, "NO")?,
            }
            st
        }
        (_, Some(a)) => {
            let mut sc = af::Scratch::new(af.n);
            sat::enumerate_arg(&af, &pre, a, None, &[], &mut sc, |e| on_set(&e, &mut w))?
        }
        (_, None) => sat::enumerate_af(&af, &pre, o.see_only, |e| on_set(e, &mut w))?,
    };
    io_err?;
    if o.problem == "CE-EL" {
        writeln!(w, "{}", sizes.count())?;
    }
    w.flush()?;

    if o.stats {
        let g = pre.g_in.iter().filter(|&&b| b).count();
        let gp = pre.g_out.iter().filter(|&&b| b).count();
        eprintln!(
            "n={} m={} grounded={} grounded_attacked={} anc={} count={} {} \
             sat_calls={} see_calls={} see_time={:.3}s credulous={} rediscovered={} free_hits={} sat_time={:.3}s unsat_time={:.3}s shrink_time={:.3}s free_time={:.3}s grounded_hits={} parse={:.3}s total={:.3}s",
            af.n,
            af.num_attacks(),
            g,
            gp,
            if q.is_some() { st.anc_size.to_string() } else { String::new() },
            sizes.count(),
            sizes.fields(),
            st.sat_calls,
            st.see_calls,
            st.see_time,
            st.credulous.map(|c| c.to_string()).unwrap_or_default(),
            st.rediscovered,
            st.free_hits,
            st.sat_time,
            st.unsat_time,
            st.shrink_time,
            st.free_time,
            st.grounded_hits,
            t_parse,
            t0.elapsed().as_secs_f64()
        );
    }
    Ok(())
}

/// `--analyze OUT -f F.af [--complete]`: one stats line on stdout for an
/// EE-EL output. `--complete`: OUT is all of el(F) (the run finished).
fn run_analyze(args: &[String]) -> Result<()> {
    let (out, f, complete) = match args {
        [out, flag, f] if flag == "-f" => (out, f, false),
        [out, flag, f, c] if flag == "-f" && c == "--complete" => (out, f, true),
        _ => bail!("usage: --analyze <ee-el-output> -f <af-file> [--complete]"),
    };
    let af = Af::from_file(Path::new(f))?;
    let text = std::fs::read_to_string(out).with_context(|| format!("reading {out}"))?;
    let (sets, truncated) = analyze::parse_sets(&text, af.n)?;
    let an = analyze::analyze(&af, &sets, truncated, complete)?;
    println!("{}", an.line(af.n));
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|a| a == "--help" || a == "-h") {
        print!("{HELP}");
        return;
    }
    if args.is_empty() || args[0] == "--version" {
        println!("{} {}", env!("CARGO_PKG_NAME"), env!("CARGO_PKG_VERSION"));
        println!("{}", env!("CARGO_PKG_AUTHORS").replace(':', ", "));
        return;
    }
    if args[0] == "--problems" {
        println!("[{}]", PROBLEMS.join(","));
        return;
    }
    if args[0] == "--analyze" {
        if let Err(e) = run_analyze(&args[1..]) {
            eprintln!("error: {e:#}");
            std::process::exit(1);
        }
        return;
    }
    if let Err(e) = parse_opts(&args).and_then(run) {
        eprintln!("error: {e:#}");
        std::process::exit(1);
    }
}

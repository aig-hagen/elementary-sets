//! ICCMA'25-style command-line interface.
//!
//!   elementary-sets [--version]              → name/version/author
//!   elementary-sets --help                   → usage
//!   elementary-sets --problems               → supported problems
//!   elementary-sets -p DC-EL -f F.af -a q    → YES + "w <elementary set of q>" | NO
//!   elementary-sets -p EE-EL -f F.af [-a q]  → one "w ..." line per elementary set
//!                                              (of q with -a, of F otherwise)
//!   elementary-sets -p CE-EL -f F.af [-a q]  → number of elementary sets
//!
//! `-fo <format>` is accepted and ignored (only the ICCMA `af` format is read).
//! Add `--stats` for statistics on stderr. Nothing but the answer goes to stdout.
//!
//! The SAT solver is linked through IPASIR (see `build.rs`).

mod af;
#[cfg(test)]
mod brute;
mod ipasir;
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
  --version          Print name, version, authors and the linked SAT solver.
  --problems         Print the supported tasks.
  --stats            Print solver statistics to stderr.
  -fo <format>       Accepted for ICCMA compatibility and ignored.
";

struct Opts {
    problem: String,
    file: String,
    query: Option<usize>, // 1-based as given
    stats: bool,
}

fn parse_opts(args: &[String]) -> Result<Opts> {
    let (mut p, mut f, mut a, mut stats) = (None, None, None, false);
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
    Ok(Opts { problem, file: f.context("missing -f")?, query: a, stats })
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
        Some(a) if o.problem == "DC-EL" => sat::Pre::new_within(&af, Some(&af.ancestors(a))),
        _ => sat::Pre::new(&af),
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
            sat::enumerate_arg(&af, &pre, a, &mut sc, |e| on_set(&e, &mut w))?
        }
        (_, None) => sat::enumerate_af(&af, &pre, |e| on_set(e, &mut w))?,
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
             sat_calls={} rediscovered={} sat_time={:.3}s unsat_time={:.3}s shrink_time={:.3}s grounded_hits={} parse={:.3}s total={:.3}s",
            af.n,
            af.num_attacks(),
            g,
            gp,
            if q.is_some() { st.anc_size.to_string() } else { String::new() },
            sizes.count(),
            sizes.fields(),
            st.sat_calls,
            st.rediscovered,
            st.sat_time,
            st.unsat_time,
            st.shrink_time,
            st.grounded_hits,
            t_parse,
            t0.elapsed().as_secs_f64()
        );
    }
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
        println!("SAT solver: {}", ipasir::signature());
        return;
    }
    if args[0] == "--problems" {
        println!("[{}]", PROBLEMS.join(","));
        return;
    }
    if let Err(e) = parse_opts(&args).and_then(run) {
        eprintln!("error: {e:#}");
        std::process::exit(1);
    }
}

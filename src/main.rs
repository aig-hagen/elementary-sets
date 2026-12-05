//! ICCMA'25-style command-line interface.
//!
//!   elementary-sets [--version]              → name/version/author
//!   elementary-sets --help                   → usage
//!   elementary-sets --problems               → supported problems
//!   elementary-sets -p DC-EL -f F.af -a q    → YES + "w <elementary set of q>" | NO
//!   elementary-sets -p EE-EL -f F.af [-a q]  → one "w ..." line per elementary set
//!                                              (of q with -a, of F otherwise)
//!   elementary-sets -p CE-EL -f F.af [-a q]  → number of elementary sets
//!   elementary-sets -p CP-EL -f F.af         → compiled el(F) (see compile.rs)
//!   elementary-sets -p DC-CO -f F.af -el F.el -a q
//!                                            → YES + "w <set of el(F) containing q>" | NO
//!   elementary-sets -p DS-PR -f F.af [-el F.el] -a q
//!                                            → YES | NO + "w <admissible set attacking el(q)>"
//!                                              (from the compiled el(F) of F with -el,
//!                                              else directly, see dspr.rs)
//!   `-el DIR` reads DIR/<file name of F>.el, so a benchmark harness can pass
//!   one fixed directory for all instances.
//!
//! `-fo <format>` is accepted and ignored (only the ICCMA `af` format is read).
//! Add `--stats` for statistics on stderr. Nothing but the answer goes to stdout.
//!
//! The SAT solver is linked through IPASIR (see `build.rs`).

mod af;
#[cfg(test)]
mod brute;
mod compile;
mod dspr;
mod ipasir;
mod sat;
mod stats;

use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

use anyhow::{bail, Context, Result};

use af::Af;

const PROBLEMS: &[&str] = &["DC-EL", "EE-EL", "CE-EL", "CP-EL", "DC-CO", "DS-PR"];

const HELP: &str = "\
Usage: elementary-sets -p <task> -f <file> [-el <compiled>] [-a <argument>] [options]

Tasks:
  DC-EL  -a <arg>    YES and a witness line \"w <elementary set of arg>\", or NO
  EE-EL  [-a <arg>]  one \"w ...\" line per elementary set (of arg, or of the whole AF)
  CE-EL  [-a <arg>]  number of elementary sets (of arg, or of the whole AF)
  CP-EL              compile: el(F) in the compiled format (for -el)

  DS-PR  -a <arg>    YES, or NO and a witness line \"w <admissible set that attacks
                     every elementary set of arg>\" (no preferred extension
                     containing it contains arg); with -el from the compiled el(F)

Tasks on a compiled el(F) (-el <compiled>, the CP-EL output for <file>):
  DC-CO  -a <arg>    YES and a witness line \"w <set of el(F) containing arg>\", or NO

  <file>      AF in ICCMA'23 format (p af n); arguments are numbered 1..n
  <compiled>  CP-EL output for <file>; rejected if incomplete or for another n.
              A directory DIR stands for DIR/<file name of <file>>.el.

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
    compiled: Option<String>,
    stats: bool,
}

/// Tasks answered from a compiled el(F), and those that may be.
const COMPILED: &[&str] = &["DC-CO"];
const MAY_COMPILED: &[&str] = &["DS-PR"];

fn parse_opts(args: &[String]) -> Result<Opts> {
    let (mut p, mut f, mut a, mut el, mut stats) = (None, None, None, None, false);
    let mut it = args.iter();
    while let Some(s) = it.next() {
        match s.as_str() {
            "-p" => p = Some(it.next().context("-p needs a value")?.clone()),
            "-f" => f = Some(it.next().context("-f needs a value")?.clone()),
            "-fo" => {
                it.next().context("-fo needs a value")?;
            }
            "-a" => a = Some(it.next().context("-a needs a value")?.trim().parse::<usize>()?),
            "-el" => el = Some(it.next().context("-el needs a value")?.clone()),
            "--stats" => stats = true,
            other => bail!("unknown option '{other}'"),
        }
    }
    let problem = p.context("missing -p")?;
    if !PROBLEMS.contains(&problem.as_str()) {
        bail!("unsupported problem '{problem}'");
    }
    if (problem.starts_with("DC") || problem.starts_with("DS")) && a.is_none() {
        bail!("{problem} needs -a");
    }
    if problem == "CP-EL" && a.is_some() {
        bail!("{problem} takes no -a");
    }
    let p = problem.as_str();
    if COMPILED.contains(&p) && el.is_none() {
        bail!("{problem} needs -el <compiled file>");
    }
    if !COMPILED.contains(&p) && !MAY_COMPILED.contains(&p) && el.is_some() {
        bail!("{problem} takes no -el");
    }
    Ok(Opts { problem, file: f.context("missing -f")?, query: a, compiled: el, stats })
}

fn write_set(w: &mut impl Write, e: &[u32]) -> std::io::Result<()> {
    write!(w, "w")?;
    for i in e {
        write!(w, " {}", i + 1)?;
    }
    writeln!(w)
}

/// The 0-based query argument, checked against `n`.
fn query_index(a: Option<usize>, n: usize) -> Result<Option<usize>> {
    match a {
        Some(a) if a == 0 || a > n => bail!("argument {a} out of range 1..={n}"),
        Some(a) => Ok(Some(a - 1)),
        None => Ok(None),
    }
}

fn run(o: Opts) -> Result<()> {
    let t0 = Instant::now();
    if let Some(el) = &o.compiled {
        return run_compiled(&o, &compiled_path(Path::new(el), Path::new(&o.file))?, t0);
    }
    let af = Af::from_file(Path::new(&o.file))?;
    let t_parse = t0.elapsed().as_secs_f64();
    let q = query_index(o.query, af.n)?;
    if o.problem == "DS-PR" {
        return run_ds_pr(&af, q.context("missing -a")?, o.stats, t_parse, t0);
    }
    if o.problem == "CP-EL" {
        // stdout gets the compiled file and nothing else
        let st = compile::compile(&af, std::io::stdout().lock())?;
        if o.stats {
            let (n, m, total) = (af.n, af.num_attacks(), t0.elapsed().as_secs_f64());
            eprintln!("n={n} m={m} {} parse={t_parse:.3}s total={total:.3}s", st.line());
        }
        return Ok(());
    }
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

/// DS-PR without a compiled el(F).
fn run_ds_pr(af: &Af, a: usize, stats: bool, t_parse: f64, t0: Instant) -> Result<()> {
    let (e, st) = dspr::skept_pr_direct(af, a)?;
    let mut w = BufWriter::new(std::io::stdout().lock());
    match &e {
        None => writeln!(w, "YES")?,
        Some(e) => {
            writeln!(w, "NO")?;
            write_set(&mut w, e)?;
        }
    }
    w.flush()?;
    if stats {
        let s = &st.sat;
        let secs = |t: f64| format!("{t:.3}s");
        let mut kv: Vec<(String, String)> = [
            ("n", af.n.to_string()),
            ("m", af.num_attacks().to_string()),
            ("anc", s.anc_size.to_string()),
            ("decided", st.decided.name().to_string()),
            ("g_attacked", st.g_attacked.to_string()),
            ("nc_extra", st.nc_extra.to_string()),
            ("att_a_units", st.att_a_units.to_string()),
            ("refinements", st.refinements.to_string()),
            ("catt_lits", st.catt_lits.to_string()),
            ("catt_drop_g", st.catt_drop_g.to_string()),
            ("catt_drop_nc", st.catt_drop_nc.to_string()),
            ("cand_size", st.cand_size.to_string()),
            ("closures", st.closures.to_string()),
            ("closure_grew", st.closure_grew.to_string()),
            ("closure_added", st.closure_added.to_string()),
            ("closure_skips", st.closure_skips.to_string()),
            ("line3_assumps", st.line3_assumps.to_string()),
            ("model_size", st.model_size.to_string()),
            ("core_size", st.core_size.to_string()),
            ("el_size", st.el_size.to_string()),
            ("core_noop", st.core_noop.to_string()),
            ("shrink_noop", st.shrink_noop.to_string()),
            ("sat_calls", s.sat_calls.to_string()),
        ]
        .map(|(k, v)| (k.to_string(), v))
        .to_vec();
        // per call kind: calls, of which UNSAT, time, of which UNSAT
        for (name, c) in [
            ("att_a", &st.att_a),
            ("line3", &st.line3),
            ("line8", &st.line8),
        ] {
            kv.push((format!("{name}_calls"), c.calls.to_string()));
            kv.push((format!("{name}_unsat"), c.unsat.to_string()));
            kv.push((format!("{name}_time"), secs(c.time)));
            kv.push((format!("{name}_unsat_time"), secs(c.unsat_time)));
        }
        kv.extend(
            [
                ("sat_time", secs(s.sat_time)),
                ("unsat_time", secs(s.unsat_time)),
                ("prep_time", secs(st.prep_time)),
                ("core_time", secs(st.core_time)),
                ("shrink_time", secs(s.shrink_time)),
                ("parse", secs(t_parse)),
                ("total", secs(t0.elapsed().as_secs_f64())),
            ]
            .map(|(k, v)| (k.to_string(), v)),
        );
        let line: Vec<String> = kv.iter().map(|(k, v)| format!("{k}={v}")).collect();
        eprintln!("{}", line.join(" "));
    }
    Ok(())
}

/// The compiled file for `-el`: the path itself, or `<dir>/<file name of F>.el`
/// if it is a directory.
fn compiled_path(el: &Path, file: &Path) -> Result<PathBuf> {
    if !el.is_dir() {
        return Ok(el.to_path_buf());
    }
    let name = file.file_name().with_context(|| format!("-f {} has no file name", file.display()))?;
    let mut name = name.to_os_string();
    name.push(".el");
    Ok(el.join(name))
}

/// Tasks on a compiled el(F).
fn run_compiled(o: &Opts, el: &Path, t0: Instant) -> Result<()> {
    let reading = || format!("reading {}", el.display());
    let mut w = BufWriter::new(std::io::stdout().lock());
    if o.problem == "DC-CO" {
        // needs only the number of arguments of F
        let n = Af::read_n(Path::new(&o.file))?;
        let t_parse = t0.elapsed().as_secs_f64();
        let a = query_index(o.query, n)?.context("missing -a")?;
        let (wit, read) = compile::dc_co(compile::open(el)?, n, a).with_context(reading)?;
        match &wit {
            Some(e) => {
                writeln!(w, "YES")?;
                write_set(&mut w, e)?;
            }
            None => writeln!(w, "NO")?,
        }
        w.flush()?;
        if o.stats {
            let total = t0.elapsed().as_secs_f64();
            eprintln!("n={n} sets_read={read} parse={t_parse:.3}s total={total:.3}s");
        }
        return Ok(());
    }
    // DS-PR
    let af = Af::from_file(Path::new(&o.file))?;
    let t_parse = t0.elapsed().as_secs_f64();
    let a = query_index(o.query, af.n)?.context("missing -a")?;
    let (e, st) = compile::ds_pr(compile::open(el)?, &af, a).with_context(reading)?;
    match &e {
        None => writeln!(w, "YES")?,
        Some(e) => {
            writeln!(w, "NO")?;
            write_set(&mut w, e)?;
        }
    }
    w.flush()?;
    if o.stats {
        let total = t0.elapsed().as_secs_f64();
        eprintln!(
            "n={} m={} anc={} sets_read={} sets_used={} sat_calls={} sat_time={:.3}s parse={t_parse:.3}s total={total:.3}s",
            af.n,
            af.num_attacks(),
            st.sat.anc_size,
            st.read,
            st.used,
            st.sat.sat_calls,
            st.sat.sat_time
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

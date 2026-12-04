//! Compiled el(F) (task CP-EL): file format, writer and reader.
//!
//! Text, one item per line, arguments 1-based, lists end with `0`:
//!
//!   c <comment>
//!   p el <n>                header; n = number of arguments of F
//!   s <members> 0           one line per elementary set (sorted), streamed
//!   x complete              last line, written only when el(F) is complete
//!
//! The `s` lines are the arguments A^el = el(F) of F^el, written as they are
//! found. The reader rejects a file without `x complete` or for another
//! number of arguments.

use std::fs::File;
use std::io::{self, BufRead, BufReader, Seek, SeekFrom, Write};
use std::path::Path;
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail};

use crate::af::Af;
use crate::sat;

/// Streaming writer of the format above; flushes at most every 100 ms.
pub struct Writer<W: Write> {
    w: W,
    last_flush: Instant,
}

const FLUSH_EVERY: Duration = Duration::from_millis(100);

impl<W: Write> Writer<W> {
    pub fn new(w: W) -> Self {
        Writer { w, last_flush: Instant::now() }
    }

    fn list(&mut self, tag: &str, xs: &[u32]) -> io::Result<()> {
        write!(self.w, "{tag}")?;
        for x in xs {
            write!(self.w, " {}", x + 1)?;
        }
        writeln!(self.w, " 0")
    }

    pub fn header(&mut self, af: &Af) -> io::Result<()> {
        writeln!(self.w, "c {} {} compiled el(F)", env!("CARGO_PKG_NAME"), env!("CARGO_PKG_VERSION"))?;
        writeln!(self.w, "p el {}", af.n)?;
        self.w.flush()
    }

    pub fn set(&mut self, e: &[u32]) -> io::Result<()> {
        self.list("s", e)?;
        if self.last_flush.elapsed() >= FLUSH_EVERY {
            self.w.flush()?;
            self.last_flush = Instant::now();
        }
        Ok(())
    }

    /// The completion marker.
    pub fn finish(&mut self) -> io::Result<()> {
        writeln!(self.w, "x complete")?;
        self.w.flush()
    }
}

/// Counters of a compile run.
#[derive(Debug, Default)]
pub struct CompileStats {
    pub sat: sat::Stats,
    pub sets: u64,
    pub credulous: usize,
    pub time: f64,
}

impl CompileStats {
    pub fn line(&self) -> String {
        format!(
            "sets={} credulous={} sat_calls={} rediscovered={} grounded_hits={} \
             sat_time={:.3}s shrink_time={:.3}s time={:.3}s",
            self.sets,
            self.credulous,
            self.sat.sat_calls,
            self.sat.rediscovered,
            self.sat.grounded_hits,
            self.sat.sat_time,
            self.sat.shrink_time,
            self.time
        )
    }
}

/// Compute el(F) and write the compiled file to `w`.
pub fn compile(af: &Af, w: impl Write) -> Result<CompileStats> {
    let t0 = Instant::now();
    let mut cw = Writer::new(w);
    cw.header(af)?;
    let pre = sat::Pre::new(af);
    let mut cred = vec![false; af.n];
    let mut sets = 0u64;
    let mut io_err: io::Result<()> = Ok(());
    let sat = sat::enumerate_af(af, &pre, |e| {
        sets += 1;
        for &x in e {
            cred[x as usize] = true;
        }
        io_err = cw.set(e);
        io_err.is_ok()
    })?;
    io_err?;
    cw.finish()?;
    let credulous = cred.iter().filter(|&&b| b).count();
    Ok(CompileStats { sat, sets, credulous, time: t0.elapsed().as_secs_f64() })
}

/// Last line of a complete file, with the newline before it.
const COMPLETE: &[u8] = b"\nx complete\n";

/// Read a compiled file for an AF with `n` arguments: check that it ends with
/// `x complete` and that its header has `n`, then call `f` on each set
/// (sorted, 0-based) until `f` returns false. Returns the number of sets read.
pub fn read_sets<R: BufRead + Seek>(mut r: R, n: usize, mut f: impl FnMut(Vec<u32>) -> bool) -> Result<u64> {
    let len = r.seek(SeekFrom::End(0))?;
    let mut tail = [0u8; COMPLETE.len()];
    if len >= tail.len() as u64 {
        r.seek(SeekFrom::End(-(tail.len() as i64)))?;
        r.read_exact(&mut tail)?;
    }
    if tail != COMPLETE {
        bail!("incomplete compiled file (no final 'x complete')");
    }
    r.seek(SeekFrom::Start(0))?;

    let (mut header, mut sets, mut line) = (false, 0u64, String::new());
    for lineno in 1.. {
        line.clear();
        if r.read_line(&mut line)? == 0 {
            break;
        }
        let ctx = || format!("line {lineno}");
        let mut it = line.split_whitespace();
        let Some(tag) = it.next() else { continue };
        match tag {
            "c" => {}
            "p" if !header => {
                if it.next() != Some("el") {
                    bail!("{}: expected 'p el <n>'", ctx());
                }
                let fn_: usize = it.next().context("missing n").with_context(ctx)?.parse().with_context(ctx)?;
                if fn_ != n {
                    bail!("compiled file is for an AF with {fn_} arguments, not {n}");
                }
                header = true;
            }
            "s" if header => {
                let s = parse_list(it, n).with_context(ctx)?;
                sets += 1;
                if !f(s) {
                    break;
                }
            }
            "x" if header => break,
            _ => {
                let l: String = line.trim_end().chars().take(40).collect();
                bail!("{}: unexpected line '{l}{}'", ctx(), if l.len() < line.trim_end().len() { " ..." } else { "" })
            }
        }
    }
    Ok(sets)
}

/// Open a compiled file for `read_sets`.
pub fn open(path: &Path) -> Result<BufReader<File>> {
    let file = File::open(path).with_context(|| format!("opening {}", path.display()))?;
    Ok(BufReader::new(file))
}

/// DC-CO: the first set containing `a` (`a` is credulously accepted iff there
/// is one) and the number of sets read.
pub fn dc_co<R: BufRead + Seek>(r: R, n: usize, a: usize) -> Result<(Option<Vec<u32>>, u64)> {
    let mut wit = None;
    let read = read_sets(r, n, |s| {
        if s.binary_search(&(a as u32)).is_ok() {
            wit = Some(s);
        }
        wit.is_none()
    })?;
    Ok((wit, read))
}

/// DS-PR: `None` if `a` is skeptically accepted wrt. preferred semantics, else
/// an admissible set `E` that attacks every elementary set of `a` (so no
/// preferred extension containing `E` contains `a`); see `sat::skept_pr`.
pub fn ds_pr<R: BufRead + Seek>(r: R, af: &Af, a: usize) -> Result<(Option<Vec<u32>>, DsStats)> {
    let anc = af.ancestors(a);
    // the sets containing a inside anc(a); they include el_F(a)
    let mut sets = Vec::new();
    let read = read_sets(r, af.n, |s| {
        if s.binary_search(&(a as u32)).is_ok() && s.iter().all(|&x| anc[x as usize]) {
            sets.push(s);
        }
        true
    })?;
    let pre = sat::Pre::new_within(af, Some(&anc));
    let (e, sat) = sat::skept_pr(af, &pre, a, &anc, &sets)?;
    Ok((e, DsStats { sat, read, used: sets.len() }))
}

/// Counters of a DS-PR query.
#[derive(Debug, Default)]
pub struct DsStats {
    pub sat: sat::Stats,
    /// sets in the file
    pub read: u64,
    /// sets containing the query inside its ancestors
    pub used: usize,
}

/// A non-empty, strictly increasing list of 1-based arguments up to `n`,
/// ended by `0` at the end of the line.
fn parse_list<'a>(mut it: impl Iterator<Item = &'a str>, n: usize) -> Result<Vec<u32>> {
    let mut v: Vec<u32> = Vec::new();
    while let Some(tok) = it.next() {
        let i: usize = tok.parse().with_context(|| format!("bad number '{tok}'"))?;
        if i == 0 {
            if v.is_empty() {
                bail!("empty set");
            }
            if it.next().is_some() {
                bail!("tokens after the terminating 0");
            }
            return Ok(v);
        }
        if i > n {
            bail!("argument {i} out of range 1..={n}");
        }
        let i = (i - 1) as u32;
        if v.last().is_some_and(|&l| l >= i) {
            bail!("list not strictly increasing");
        }
        v.push(i);
    }
    bail!("list without terminating 0")
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::io::Cursor;

    use super::*;
    use crate::brute::{self, Rng};

    /// F1 from the paper: a=0 b=1 c=2 d=3 e=4 f=5
    fn f1() -> Af {
        Af::new(6, [(1, 0), (2, 1), (3, 1), (2, 4), (4, 2), (3, 5), (5, 3), (5, 5)])
    }

    fn compiled(af: &Af) -> String {
        let mut out = Vec::new();
        compile(af, &mut out).unwrap();
        String::from_utf8(out).unwrap()
    }

    fn read(text: &str, n: usize) -> Result<Vec<Vec<u32>>> {
        let mut sets = Vec::new();
        read_sets(Cursor::new(text), n, |s| {
            sets.push(s);
            true
        })?;
        Ok(sets)
    }

    #[test]
    fn paper_f1() {
        let af = f1();
        let sets: BTreeSet<Vec<u32>> = read(&compiled(&af), 6).unwrap().into_iter().collect();
        assert_eq!(sets, [vec![2], vec![3], vec![4], vec![0, 2], vec![0, 3]].into());
    }

    /// Sets against brute force.
    #[test]
    fn random_vs_brute_force() {
        let mut rng = Rng::new(5);
        for round in 0..1500 {
            let n = 1 + round % 11;
            let af = brute::random_af(&mut rng, n, [0.1, 0.2, 0.3, 0.5][round % 4]);
            let list = read(&compiled(&af), n).unwrap();
            let sets: BTreeSet<Vec<u32>> = list.iter().cloned().collect();
            assert_eq!(sets.len(), list.len(), "duplicate set, af {af:?}");
            assert_eq!(sets, brute::el_af(&af), "af {af:?}");
        }
    }

    /// DC-CO: a witness iff credulously accepted, and the witness is in el(F).
    #[test]
    fn dc_co_vs_brute_force() {
        let mut rng = Rng::new(17);
        for round in 0..1000 {
            let n = 1 + round % 11;
            let af = brute::random_af(&mut rng, n, [0.1, 0.2, 0.3, 0.5][round % 4]);
            let text = compiled(&af);
            let el = brute::el_af(&af);
            for a in 0..n {
                let (wit, _) = dc_co(Cursor::new(&text), n, a).unwrap();
                let cred = !brute::el_arg(&af, a).is_empty();
                match wit {
                    Some(s) => assert!(cred && s.contains(&(a as u32)) && el.contains(&s), "af {af:?} a {a}"),
                    None => assert!(!cred, "af {af:?} a {a}"),
                }
            }
        }
    }

    /// DS-PR: the answer, and for NO an admissible E without a that no
    /// admissible superset containing a extends.
    #[test]
    fn ds_pr_vs_brute_force() {
        let mut rng = Rng::new(23);
        let (mut yes, mut no) = (0, 0);
        for round in 0..1000 {
            let n = 1 + round % 11;
            let af = brute::random_af(&mut rng, n, [0.1, 0.2, 0.3, 0.5][round % 4]);
            let text = compiled(&af);
            let ad = brute::admissible_masks(&af);
            for a in 0..n {
                let (e, _) = ds_pr(Cursor::new(&text), &af, a).unwrap();
                match e {
                    None => {
                        assert!(brute::skept_pr(&af, a), "af {af:?} a {a}");
                        yes += 1;
                    }
                    Some(e) => {
                        assert!(!brute::skept_pr(&af, a), "af {af:?} a {a}");
                        let m = e.iter().fold(0u32, |m, &i| m | 1 << i);
                        assert!(ad.contains(&m), "not admissible: af {af:?} a {a} e {e:?}");
                        assert!(!ad.iter().any(|&m2| m2 & m == m && m2 >> a & 1 == 1), "af {af:?} a {a} e {e:?}");
                        no += 1;
                    }
                }
            }
        }
        assert!(yes > 500 && no > 500, "yes {yes} no {no}");
    }

    #[test]
    fn stops_early() {
        let af = f1();
        let mut seen = 0;
        let read = read_sets(Cursor::new(compiled(&af)), 6, |_| {
            seen += 1;
            seen < 2
        })
        .unwrap();
        assert_eq!((seen, read), (2, 2));
    }

    #[test]
    fn rejects_bad_files() {
        let af = f1();
        let text = compiled(&af);
        // no completion marker
        assert!(read(&text.replace("x complete\n", ""), 6).is_err());
        let partial: String = text.lines().take(4).map(|l| format!("{l}\n")).collect();
        assert!(read(&partial, 6).is_err());
        assert!(read("", 6).is_err());
        // another number of arguments
        assert!(read(&text, 7).is_err());
        // malformed lines
        assert!(read(&text.replacen("s 3 0", "s 3", 1), 6).is_err());
        assert!(read(&text.replacen("s 3 0", "s 7 0", 1), 6).is_err());
        assert!(read(&text.replacen("s 3 0", "s 3 3 0", 1), 6).is_err());
        assert!(read(&text.replacen("s 3 0", "s 0", 1), 6).is_err());
        assert!(read(&text.replacen("s 3 0", "s 3 0 4", 1), 6).is_err());
        assert!(read(&text.replacen("p el", "q el", 1), 6).is_err());
    }
}

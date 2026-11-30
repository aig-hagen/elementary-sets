#!/usr/bin/env python3
"""Experiment dc-el (DC-EL vs mu-toksia DC-CO): results table and cactus plot.

Usage: analyze_dc_el.py <dc-el.csv> [--timeout 1200] [--table OUT.tex] [--plot OUT.pdf|.png|.pgf] [--ymin K] [--logx]

Input: the argbench results CSV (one row per run: solver, instance,
repetition, status, verdict, wall_time, ...).

Per (solver, instance), the runtime is the mean wall time over the
repetitions; the instance is a timeout if any repetition is not `ok`.

Table columns:
  RT      total runtime on solved instances (s)
  #TO     number of timeouts
  PAR-2   mean runtime over all instances, a timeout counts 2 x timeout
  #VBS    instances where the solver is fastest (ties count for each tied
          solver); the VBS row takes the per-instance minimum
Printed as text (also per repetition) and as a booktabs LaTeX table;
`--table` also writes the LaTeX table to a file.

The cactus plot shows, per solver, the number of instances solved (y) within
a given runtime (x), with the timeout as a red dashed line; `--ymin` cuts the
easiest instances (all solvers are nearly identical there).
"""
import argparse
import csv
import statistics as st
from collections import defaultdict


def load(path):
    runs = defaultdict(list)  # (solver, instance) -> [(rep, ok, wall)]
    for r in csv.DictReader(open(path, newline="")):
        runs[(r["solver"], r["instance"])].append((int(r["repetition"]), r["status"] == "ok", float(r["wall_time"])))
    solvers = sorted({s for s, _ in runs})
    insts = sorted({i for _, i in runs})
    reps = sorted({rep for v in runs.values() for rep, _, _ in v})
    return runs, solvers, insts, reps


def times(runs, solvers, insts, rep=None):
    """solver -> instance -> runtime, or None for a timeout."""
    out = {}
    for s in solvers:
        out[s] = {}
        for i in insts:
            rs = [x for x in runs[(s, i)] if rep is None or x[0] == rep]
            out[s][i] = st.mean(w for _, _, w in rs) if all(ok for _, ok, _ in rs) else None
    return out


def table(t, insts, timeout):
    """Rows (name, RT, #TO, PAR-2, #VBS) for the solvers and the VBS."""
    names = list(t)
    vbs = {i: min((t[s][i] for s in names if t[s][i] is not None), default=None) for i in insts}
    rows = []
    for name, tt in [(s, t[s]) for s in names] + [("VBS", vbs)]:
        solved = [x for x in tt.values() if x is not None]
        to = len(insts) - len(solved)
        rt = sum(solved)
        par2 = (rt + to * 2 * timeout) / len(insts)
        nvbs = sum(1 for i in insts if tt[i] is not None and tt[i] == vbs[i]) if name != "VBS" else None
        rows.append((name, rt, to, par2, nvbs))
    return rows


def print_table(rows, title):
    print(title)
    print(f"{'solver':20} {'RT':>10} {'#TO':>4} {'PAR-2':>8} {'#VBS':>5}")
    for name, rt, to, p2, v in rows:
        print(f"{name:20} {rt:10.2f} {to:4d} {p2:8.2f} {'--' if v is None else v:>5}")
    print()


def latex(rows, n, timeout):
    best = {k: min(r[k] for r in rows[:-1]) for k in (1, 2, 3)}
    bmax = max(r[4] for r in rows[:-1])
    out = [r"\begin{tabular}{lrrrr}", r"\toprule", r"Solver & RT & \#TO & PAR-2 & \#VBS \\", r"\midrule"]
    for name, rt, to, p2, v in rows[:-1]:
        cell = lambda x, k, fmt: (r"\bf " if x == best[k] else "") + fmt.format(x)
        out.append(f"{name} & {cell(rt, 1, '{:,.2f}')} & {cell(to, 2, '{}')} & {cell(p2, 3, '{:.2f}')} & "
                   f"{(r'\bf ' if v == bmax else '') + str(v)} \\\\")
    name, rt, to, p2, _ = rows[-1]
    out += [r"\midrule", f"VBS & {rt:,.2f} & {to} & {p2:.2f} & -- \\\\", r"\bottomrule", r"\end{tabular}",
            f"% {n} instances, timeout {timeout:g} s; runtime per instance = mean over repetitions,"
            " timeout if any repetition timed out"]
    return "\n".join(out)


def cactus(t, timeout, out, ymin, logx):
    import matplotlib

    matplotlib.use("pgf" if out.endswith(".pgf") else "Agg")
    import matplotlib.pyplot as plt

    plt.rcParams.update({"font.family": "serif", "font.size": 14, "pgf.texsystem": "pdflatex"})
    style = [{"marker": "o", "linestyle": "-"}, {"marker": "x", "linestyle": "--"},
             {"marker": "^", "linestyle": ":"}, {"marker": "D", "linestyle": "-."}]
    fig, ax = plt.subplots(figsize=(7, 7))
    for k, (s, tt) in enumerate(t.items()):
        xs = sorted(x for x in tt.values() if x is not None)
        ax.plot(xs, range(1, len(xs) + 1), marker=style[k]["marker"], linestyle=style[k]["linestyle"],
                markersize=4, markerfacecolor="none", linewidth=1, label=s)
    ax.axvline(x=timeout, color="r", linestyle="--")
    ax.set_xlabel("runtime (s)")
    ax.set_ylabel("instances solved")
    if logx:
        ax.set_xscale("log")
    ax.set_ylim(ymin, None)
    ax.grid(True, linestyle=":", linewidth=0.8)
    ax.legend(loc="lower right")
    fig.savefig(out, bbox_inches="tight")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("csv")
    ap.add_argument("--timeout", type=float, default=1200.0)
    ap.add_argument("--table", help="write the LaTeX table to this file")
    ap.add_argument("--plot", help="cactus plot file (.pdf, .png or .pgf)")
    ap.add_argument("--ymin", type=int, default=0, help="lower y limit of the cactus plot")
    ap.add_argument("--logx", action="store_true", help="log-scale runtime axis")
    a = ap.parse_args()

    runs, solvers, insts, reps = load(a.csv)
    print(f"{a.csv}: {len(insts)} instances, solvers {solvers}, repetitions {reps}, timeout {a.timeout:g} s\n")
    rows = table(times(runs, solvers, insts), insts, a.timeout)
    print_table(rows, "== mean over repetitions (timeout if any repetition timed out)")
    for rep in reps:
        print_table(table(times(runs, solvers, insts, rep), insts, a.timeout), f"== repetition {rep}")
    tex = latex(rows, len(insts), a.timeout)
    print(tex)
    if a.table:
        with open(a.table, "w") as f:
            f.write(tex + "\n")
        print(f"\nwrote {a.table}")
    if a.plot:
        cactus(times(runs, solvers, insts), a.timeout, a.plot, a.ymin, a.logx)
        print(f"\nwrote {a.plot}")


if __name__ == "__main__":
    main()

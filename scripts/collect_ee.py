#!/usr/bin/env python3
"""Turn an argbench EE-EL experiment into one CSV row per instance.

Usage: collect_ee.py <argbench-results-dir> <out.csv> [--solver NAME] [-j N]
                     [--max-set-bytes B] [--complete-only]

For every EE-EL run in manifest.jsonl, runs `elementary-sets --analyze` on its
stdout.log (the sets found, also after a timeout kill) and the instance file
(the `-f` argument of the recorded command). `complete` is true only for
status `ok`; for `timeout`/`oom` the counts are lower bounds.

With --max-set-bytes, runs whose longest output line (one set) is larger are
not analyzed (`skipped` column). Finished runs are analyzed with `--complete`.
With --complete-only, only finished runs are analyzed; timeout/oom runs keep a
row with their status but are skipped.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "..", "target", "release", "elementary-sets")


def longest_line(path):
    with open(path, "rb") as f:
        return max((len(line) for line in f), default=0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results")
    ap.add_argument("out")
    ap.add_argument("--solver")
    ap.add_argument("--bin", default=BIN)
    ap.add_argument("-j", type=int, default=1, help="parallel --analyze calls")
    ap.add_argument("--max-set-bytes", type=int, help="skip runs with a longer set line")
    ap.add_argument("--complete-only", action="store_true", help="skip runs that did not finish")
    a = ap.parse_args()

    rows, keys = [], []
    with open(os.path.join(a.results, "manifest.jsonl")) as f:
        records = [json.loads(line) for line in f if line.strip()]
    # with --rerun a later record replaces an earlier one
    latest = {}
    for r in records:
        if r["task"] == "EE-EL" and (a.solver is None or r["solver"] == a.solver):
            latest[(r["solver"], r["benchmark"], r["instance"], r["repetition"])] = r
    def one(item):
        (solver, bench, inst, rep), r = item
        row = {"solver": solver, "benchmark": bench, "instance": inst, "repetition": rep,
               "status": r["status"], "complete": r["status"] == "ok", "wall_time": r["wall_time"]}
        cmd, out = r.get("cmd") or [], r.get("stdout_path")
        if out and not os.path.isabs(out):
            out = os.path.join(a.results, out)
        if "-f" not in cmd or not out or not os.path.exists(out):
            row["error"] = "no command or stdout"
        elif a.complete_only and r["status"] != "ok":
            row["skipped"] = f"partial ({r['status']})"
        elif a.max_set_bytes and longest_line(out) > a.max_set_bytes:
            row["skipped"] = f"set line > {a.max_set_bytes} bytes"
        else:
            # a finished run without a query printed all of el(F): --analyze can
            # use the fast rule (with -a the output is only el(a))
            complete = ["--complete"] if r["status"] == "ok" and "-a" not in cmd else []
            p = subprocess.run([a.bin, "--analyze", out, "-f", cmd[cmd.index("-f") + 1], *complete],
                               capture_output=True, text=True)
            if p.returncode != 0:
                row["error"] = p.stderr.strip()
            else:
                row.update(kv.split("=", 1) for kv in p.stdout.split())
        msg = row.get("error") or row.get("skipped")
        print(f"{inst}: {msg or 'done'}", file=sys.stderr, flush=True)
        return row

    with ThreadPoolExecutor(a.j) as pool:
        rows = list(pool.map(one, sorted(latest.items())))
    for row in rows:
        keys += [k for k in row if k not in keys]

    with open(a.out, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=keys)
        w.writeheader()
        w.writerows(rows)
    skipped = sum("skipped" in r for r in rows)
    print(f"{len(rows)} runs, {sum(r['complete'] for r in rows)} complete, {skipped} skipped -> {a.out}")


if __name__ == "__main__":
    main()

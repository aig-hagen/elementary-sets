#!/usr/bin/env python3
"""Exp 1: full distributions of el(F) per instance, one JSON line each.

Usage:
  exp1_profile.py file <sets.out> <af> --instance NAME --source LABEL [--complete] [--wall S]
  exp1_profile.py argbench <results-dir> --source LABEL [-j N] [--af-dir DIR]

Reads EE-EL output (`w a b c` lines; a cut-off last line is ignored) and the
AF (ICCMA'23 format). For partial runs (not complete) all numbers are about the
sets found so far, i.e. lower bounds.

Fields:
  n, m, grounded           |args|, |attacks|, |grounded extension|
  count                    number of sets
  size_hist                {size: #sets}
  size_in_g_hist           {size: #sets that are subsets of the grounded extension}
  minsize_hist             {min size of a set containing a: #args}, over args in some set
                           (= the smallest set in el(a): a smallest set containing a is in el(a))
Complete runs only (from `elementary-sets --analyze --complete --dump`):
  el_hist_g / el_hist_ng   {|el(a)|: #args}, a in G / a not in G (0 = not credulous)
  owners_hist              {#members the set is elementary for: #sets}
  owners_by_size           {size: [#sets, sum of owners]}
  elaf                     elementary AF F^el (`--elaf`): edges (= |R^el|/2, it is symmetric),
                           density, isolated (= |gr(F^el)|), ideal (= |U gr(F^el)| = |ideal(F)|),
                           components, components_nontrivial, largest_component
  elaf_deg_hist            {degree in F^el: #sets}
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

BIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "target", "release", "elementary-sets")


def read_af(path):
    n, att = None, []
    with open(path) as f:
        for line in f:
            if not line.strip() or line.startswith("#"):
                continue
            if line.startswith("p "):
                n = int(line.split()[2])
                continue
            a, b = line.split()
            att.append((int(a) - 1, int(b) - 1))
    return n, att


def grounded(n, att):
    attackers = [[] for _ in range(n)]
    out = [[] for _ in range(n)]
    for a, b in att:
        attackers[b].append(a)
        out[a].append(b)
    alive = [len(attackers[x]) for x in range(n)]  # attackers not yet defeated
    ing = [False] * n
    defeated = [False] * n
    stack = [x for x in range(n) if alive[x] == 0]
    for x in stack:
        ing[x] = True
    while stack:
        x = stack.pop()
        for y in out[x]:
            if not defeated[y]:
                defeated[y] = True
                for z in out[y]:
                    alive[z] -= 1
                    if alive[z] == 0 and not ing[z]:
                        ing[z] = True
                        stack.append(z)
    return ing


def profile(sets_path, af_path, instance, source, complete, wall=None):
    n, att = read_af(af_path)
    g = grounded(n, att)
    inset = [0] * n
    minsize = [0] * n
    sizes = []
    size_hist, size_in_g = Counter(), Counter()
    count = 0
    with open(sets_path, "rb") as f:
        prev = None
        for line in f:
            if prev is not None:
                count += 1
                _one(prev, inset, minsize, g, size_hist, size_in_g, sizes)
            prev = line
        if prev is not None and prev.endswith(b"\n"):
            _one(prev, inset, minsize, g, size_hist, size_in_g, sizes)
    count = len(sizes)
    ms = Counter(minsize[x] for x in range(n) if inset[x])
    p = dict(instance=instance, source=source, complete=complete, wall=wall, n=n, m=len(att),
             grounded=sum(g), count=count, in_some_set=sum(1 for x in inset if x),
             size_hist=size_hist, size_in_g_hist=size_in_g, minsize_hist=ms)
    if complete:
        el, owners, line, deg = dump(sets_path, af_path)
        assert len(el) == n and len(owners) == count, (instance, len(el), len(owners))
        el_g, el_ng, oh, obs = Counter(), Counter(), Counter(), {}
        for x in range(n):
            (el_g if g[x] else el_ng)[el[x]] += 1
        for k, o in zip(sizes, owners):
            oh[o] += 1
            c = obs.setdefault(k, [0, 0])
            c[0] += 1
            c[1] += o
        p.update(el_hist_g=el_g, el_hist_ng=el_ng, owners_hist=oh, owners_by_size=obs,
                 max_el_arg=max(el, default=0),
                 elaf={k[5:]: _num(v) for k, v in line.items() if k.startswith("elaf_")},
                 elaf_deg_hist=Counter(deg))
    return p


def dump(sets_path, af_path):
    with tempfile.NamedTemporaryFile("r", suffix=".dump") as t:
        r = subprocess.run([BIN, "--analyze", sets_path, "-f", af_path, "--complete", "--elaf", "--dump", t.name],
                           check=True, stdout=subprocess.PIPE, text=True)
        lines = open(t.name).read().split("\n")
    line = dict(kv.split("=", 1) for kv in r.stdout.split())
    ints = [[int(x) for x in lines[i].split()] for i in range(3)]
    return ints[0], ints[1], line, ints[2]


def _num(v):
    if v == "":
        return None
    try:
        return int(v)
    except ValueError:
        return float(v)


def _one(line, inset, minsize, g, size_hist, size_in_g, sizes):
    parts = line.split()
    if not parts or parts[0] != b"w":
        return
    xs = [int(t) - 1 for t in parts[1:]]
    k = len(xs)
    sizes.append(k)
    size_hist[k] += 1
    allg = True
    for x in xs:
        inset[x] = 1
        if minsize[x] == 0 or k < minsize[x]:
            minsize[x] = k
        allg = allg and g[x]
    if allg:
        size_in_g[k] += 1


def argbench_jobs(d, af_dir):
    latest = {}
    for line in open(os.path.join(d, "manifest.jsonl")):
        if line.strip():
            r = json.loads(line)
            if r["task"] == "EE-EL":
                latest[r["instance"]] = r
    for inst, r in sorted(latest.items()):
        cmd = r.get("cmd") or []
        af = cmd[cmd.index("-f") + 1] if "-f" in cmd else os.path.join(af_dir, inst)
        out = r["stdout_path"]
        if not os.path.isabs(out):
            out = os.path.join(d, out)
        yield (out, af, inst, r["status"], r["status"] == "ok", r.get("wall_time"))


def _run(job, source):
    out, af, inst, status, complete, wall = job
    p = profile(out, af, inst, source, complete, wall)
    p["status"] = status
    return p


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="mode", required=True)
    f = sub.add_parser("file")
    f.add_argument("sets")
    f.add_argument("af")
    f.add_argument("--instance", required=True)
    f.add_argument("--source", required=True)
    f.add_argument("--complete", action="store_true")
    f.add_argument("--wall", type=float)
    b = sub.add_parser("argbench")
    b.add_argument("dir")
    b.add_argument("--source", required=True)
    b.add_argument("-j", type=int, default=1)
    b.add_argument("--af-dir", default="")
    a = ap.parse_args()
    if a.mode == "file":
        p = profile(a.sets, a.af, a.instance, a.source, a.complete, a.wall)
        p["status"] = "ok" if a.complete else "partial"
        print(json.dumps(p), flush=True)
        return
    jobs = list(argbench_jobs(a.dir, a.af_dir))
    # biggest outputs first, so the pool doesn't end on one long job
    jobs.sort(key=lambda j: -os.path.getsize(j[0]) if os.path.exists(j[0]) else 0)
    with ProcessPoolExecutor(a.j) as ex:
        futs = [ex.submit(_run, j, a.source) for j in jobs]
        for fu in futs:
            try:
                print(json.dumps(fu.result()), flush=True)
            except Exception as e:  # noqa: BLE001
                print(f"error: {e}", file=sys.stderr)


if __name__ == "__main__":
    main()

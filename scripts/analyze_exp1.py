#!/usr/bin/env python3
"""Summarize exp 1 (el(F) on ICCMA'25) from collect_ee.py's CSV.

Usage: analyze_exp1.py <exp1-ee.csv>

Only complete runs (status ok) are used; partial runs are counted per family
but not analysed. Per instance: |el(F)| (`count`), set sizes, and |el(a)|.
"""
import csv
import re
import statistics as st
import sys
from collections import defaultdict


def family(inst):
    if ".gml." in inst:
        return "transit"
    if "-result_b" in inst:
        return "result"
    m = re.match(r"n\d+p\d+q\d+", inst)
    if m:
        return "npq"
    return re.split(r"[_\-.]|\d", inst)[0]


def f(x):
    return float(x) if x not in ("", None) else None


def summary(rows):
    """One dict of summary values over complete instances."""
    ok = [r for r in rows if r["status"] == "ok"]
    out = {"inst": len(rows), "ok": len(ok)}
    if not ok:
        return out
    cnt = [int(r["count"]) for r in ok]
    nz = [r for r in ok if int(r["count"]) > 0]
    out.update(
        zero=sum(c == 0 for c in cnt),
        cnt_med=st.median(cnt),
        cnt_max=max(cnt),
        n_med=st.median(int(r["n"]) for r in ok),
    )
    if nz:
        rel = [f(r["mean_size"]) / int(r["n"]) for r in nz]
        cred = [int(r["credulous"]) / int(r["n"]) for r in nz]
        out.update(
            size_mean=st.mean(f(r["mean_size"]) for r in nz),
            size_med=st.median(f(r["median_size"]) for r in nz),
            size_max=max(int(r["max_size"]) for r in nz),
            rel_mean=st.mean(rel),
            rel_max=max(f(r["max_size"]) / int(r["n"]) for r in nz),
            cred=st.mean(cred),
            el_all=st.mean(f(r["mean_el_arg"]) for r in nz),
            el_cred=st.mean(f(r["mean_el_arg_cred"]) for r in nz),
            el_max=max(int(r["max_el_arg"]) for r in nz),
        )
    return out


COLS = [  # key, header, format
    ("inst", "inst", "{:d}"), ("ok", "ok", "{:d}"), ("n_med", "n~", "{:.0f}"),
    ("zero", "|el|=0", "{:d}"), ("cnt_med", "|el|~", "{:.0f}"), ("cnt_max", "|el|max", "{:d}"),
    ("size_mean", "size", "{:.1f}"), ("size_med", "size~", "{:.1f}"), ("size_max", "sizemax", "{:d}"),
    ("rel_mean", "size/n", "{:.3f}"), ("rel_max", "max/n", "{:.3f}"), ("cred", "cred/n", "{:.2f}"),
    ("el_all", "el(a)", "{:.2f}"), ("el_cred", "el(a)cr", "{:.2f}"), ("el_max", "el(a)max", "{:d}"),
]


def line(name, s):
    cells = [s.get(k) for k, _, _ in COLS]
    return f"{name:<11}" + "".join(
        f"{(fmt.format(v) if v is not None else '-'):>9}" for v, (_, _, fmt) in zip(cells, COLS)
    )


def main():
    rows = list(csv.DictReader(open(sys.argv[1])))
    fams = defaultdict(list)
    for r in rows:
        fams[family(r["instance"])].append(r)
    print(f"{'family':<11}" + "".join(f"{h:>9}" for _, h, _ in COLS))
    for name in sorted(fams, key=lambda k: (-len(fams[k]), k)):
        print(line(name, summary(fams[name])))
    print(line("ALL", summary(rows)))
    print("\n~ median; size, size/n, cred/n, el(a) are means over instances with |el(F)| > 0;")
    print("el(a): mean over all n arguments, el(a)cr: over credulous ones only")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pilot mode: replace out/jobs by 4 jobs: job0 = all parts of the 50 list statements; jobs 1-3 = for U, P1, P2a the
smallest, the median and the largest part (one statement per job, one part per lane). Prints `chunks=[...]`.
usage: pilot.py OUT LANES"""
import glob, os, sys
out, lanes = sys.argv[1], int(sys.argv[2])
for f in glob.glob(os.path.join(out, "jobs", "job*.txt")): os.remove(f)
def parts(s):
    return [(int(l.split()[6]), int(l.split()[1])) for l in open(os.path.join(out, "plans", s, "plan.txt")) if l.startswith("P ")]
names = [l.split("\t")[0] for l in open(os.path.join(out, "stmts.tsv"))]
rows = []
k = 0
for s in names:
    if s.startswith("T"):
        for lv, g in parts(s): rows.append((k % lanes, s, g, lv)); k += 1
open(os.path.join(out, "jobs", "job0.txt"), "w").write("".join("%d\t%s\t%d\t%d\n" % r for r in rows))
for j, s in enumerate(["U", "P1", "P2a"], 1):
    p = sorted(parts(s)); pick = [p[0], p[len(p) // 2], p[-1]]
    open(os.path.join(out, "jobs", "job%d.txt" % j), "w").write("".join("%d\t%s\t%d\t%d\n" % (i % lanes, s, g, lv) for i, (lv, g) in enumerate(pick)))
print("chunks=[0, 1, 2, 3]")

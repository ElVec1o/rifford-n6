#!/usr/bin/env python3
"""Pack the parts of all statements into NJOBS jobs x LANES lanes (longest first, least loaded lane).
Cost of a part = its leaves (+ 200 per part for start-up). Writes OUT/jobs/job<j>.txt (lane, stmt, g, leaves)
and prints `chunks=[...]` for $GITHUB_OUTPUT.   usage: pack.py OUT NJOBS LANES"""
import heapq, json, os, sys
out, nj, lanes = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
parts = []
for line in open(os.path.join(out, "stmts.tsv")):
    name = line.split("\t")[0]
    for l in open(os.path.join(out, "plans", name, "plan.txt")):
        if l.startswith("P "):
            f = l.split(); parts.append((int(f[6]) + 200, name, int(f[1]), int(f[6])))
parts.sort(reverse=True)
nb = nj * lanes
heap = [(0, b) for b in range(nb)]; heapq.heapify(heap); bins = [[] for _ in range(nb)]
for c, name, g, lv in parts:
    load, b = heapq.heappop(heap); bins[b].append((name, g, lv)); heapq.heappush(heap, (load + c, b))
os.makedirs(os.path.join(out, "jobs"), exist_ok=True)
used = []
for j in range(nj):
    rows = [(ln, n, g, lv) for ln in range(lanes) for (n, g, lv) in bins[j * lanes + ln]]
    if not rows: continue
    used.append(j)
    with open(os.path.join(out, "jobs", "job%d.txt" % j), "w") as fh:
        for r in rows: fh.write("%d\t%s\t%d\t%d\n" % r)
loads = sorted(sum(lv + 200 for (_, _, lv) in b) for b in bins)
sys.stderr.write("parts=%d jobs=%d lanes/job=%d lane load (leaves): min=%d median=%d max=%d\n"
                 % (len(parts), len(used), lanes, loads[0], loads[len(loads) // 2], loads[-1]))
assert len(used) <= 256
print("chunks=" + json.dumps(used))

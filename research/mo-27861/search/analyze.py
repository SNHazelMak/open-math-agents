"""Analyse the Aut-graph produced by autgraph.g.

Edges: SmallGroup(n,i) -> IdGroup(Aut SmallGroup(n,i)).
Reports: certified radius R (every order <= R fully processed with LIMIT >= R),
all cycles (length 1 = stable groups, length >= 2 = SOLVE), and tower traces.
Usage: py analyze.py OUTDIR [LIMIT]
"""
import os
import re
import sys

out = sys.argv[1]
limit = int(sys.argv[2]) if len(sys.argv) > 2 else 2000

edges, flag, cover = {}, {}, {}
nrs = {}
for fn in os.listdir(out):
    m = re.fullmatch(r"nr_(\d+)\.txt", fn)
    if m:
        nrs[int(m.group(1))] = int(open(os.path.join(out, fn)).read().split()[0])
    m = re.fullmatch(r"ag_(\d+)_(\d+)\.txt\.done", fn)
    if m:
        p = open(os.path.join(out, fn)).read().split()
        cover.setdefault(int(p[0]), set()).update(range(int(p[1]), int(p[2]) + 1))
    m = re.fullmatch(r"ag_(\d+)_(\d+)\.txt", fn)
    if not m:
        continue
    for line in open(os.path.join(out, fn)):
        p = line.split()
        if len(p) < 7:
            continue
        g = (int(p[0]), int(p[1]))
        flag[g] = p[2]
        if p[2] == "ok":
            edges[g] = (int(p[4]), int(p[5]))
done = {n for n, c in cover.items() if n in nrs and len(c) == nrs[n]}
big = sorted(g for g, f in flag.items() if f == "big")
print(f"'big' nodes (|Aut| > LIMIT or no IdGroup): {len(big)}")
R = 0
while R + 1 in done and R + 1 <= limit:
    R += 1
print(f"orders done: {len(done)}; contiguous certified radius R = {R}")
print(f"nodes: {len(flag)}; edges: {len(edges)}")

stable, cycles, seen = [], [], {}
for g in edges:
    path, idx, cur = [], {}, g
    while cur in edges and cur not in idx and cur not in seen:
        idx[cur] = len(path)
        path.append(cur)
        cur = edges[cur]
    if cur in idx:
        cyc = path[idx[cur]:]
        if len(cyc) == 1:
            stable.append(cyc[0])
        else:
            cycles.append(cyc)
    for v in path:
        seen[v] = True

print("stable groups (G = Aut G):", sorted(stable))
print("NONTRIVIAL CYCLES:", cycles if cycles else "none")
fixed_in = {}
for g in edges:
    cur, k = g, 0
    while cur in edges and edges[cur] != cur and k < 50:
        cur, k = edges[cur], k + 1
    if cur in edges and edges[cur] == cur and k >= 3:
        fixed_in[g] = (k, cur)
longest = sorted(fixed_in.items(), key=lambda t: -t[1][0])[:15]
print("longest towers reaching a stable group (steps, endpoint):")
for g, (k, e) in longest:
    print("  ", g, k, e)

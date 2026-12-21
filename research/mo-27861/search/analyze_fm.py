"""Analyse the twisted graphs K -> F_m(K) = Omega_m(Z(K)) : Aut(K) from fmap.g.

For complete H with H/H' = C_m and no common direct factor with K,
Aut(H x K) = H x F_m(K), so an F_m-cycle of length >= 2 gives a witness G = H x K.
'same' rows reuse the Aut edge from ag_ files.
Usage: py analyze_fm.py OUTDIR [LIMIT]
"""
import os
import re
import sys
from collections import defaultdict

out = sys.argv[1]
limit = int(sys.argv[2]) if len(sys.argv) > 2 else 2000

ag = {}
nrs, cover = {}, defaultdict(set)
fm = defaultdict(dict)       # m -> {g: target or None(big)}
for fn in os.listdir(out):
    p = os.path.join(out, fn)
    if (mm := re.fullmatch(r"nr_(\d+)\.txt", fn)):
        nrs[int(mm.group(1))] = int(open(p).read().split()[0])
    elif (mm := re.fullmatch(r"fm_(\d+)_(\d+)\.txt\.done", fn)):
        q = open(p).read().split()
        cover[int(q[0])].update(range(int(q[1]), int(q[2]) + 1))
    elif re.fullmatch(r"ag_(\d+)_(\d+)\.txt", fn):
        for line in open(p):
            q = line.split()
            if len(q) >= 7 and q[2] == "ok":
                ag[(int(q[0]), int(q[1]))] = (int(q[4]), int(q[5]))
for fn in os.listdir(out):
    if not re.fullmatch(r"fm_(\d+)_(\d+)\.txt", fn):
        continue
    for line in open(os.path.join(out, fn)):
        q = line.split()
        if len(q) < 8:
            continue
        m, g, fl = int(q[0]), (int(q[1]), int(q[2])), q[3]
        if fl == "ok":
            fm[m][g] = (int(q[5]), int(q[6]))
        elif fl == "same":
            fm[m][g] = ag.get(g)
        elif fl == "big":
            fm[m][g] = None
        # zl / cyc: cannot lie on a cycle of length >= 2

done = {n for n, c in cover.items() if n in nrs and len(c) == nrs[n]}
R = 0
while R + 1 in done and R + 1 <= limit:
    R += 1
print(f"fm orders done: {len(done)}; contiguous radius R = {R}")
for m in sorted(fm):
    e = {g: t for g, t in fm[m].items() if t is not None}
    big = sum(1 for t in fm[m].values() if t is None)
    fixed, cycles, seen = [], [], set()
    for g in e:
        path, idx, cur = [], {}, g
        while cur in e and cur not in idx and cur not in seen:
            idx[cur] = len(path)
            path.append(cur)
            cur = e[cur]
        if cur in idx:
            c = path[idx[cur]:]
            (fixed if len(c) == 1 else cycles).append(c if len(c) > 1 else c[0])
        seen.update(path)
    print(f"m={m}: nodes {len(fm[m])}, edges {len(e)}, big {big}, fixed {len(fixed)}")
    print(f"   fixed points: {sorted(fixed)[:40]}")
    print(f"   NONTRIVIAL CYCLES: {cycles if cycles else 'none'}")

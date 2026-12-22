"""O3_ver2: independent census extraction (verifier 2).
Writes O3_ver2_gap.txt (prime-ratio rows, same columns as O3_rev_gap.txt) and
O3_ver2_light_<k>.txt (theory-light candidates: s>511, s <= n*maxprime(s))."""
from pathlib import Path
here = Path(__file__).resolve().parent
census = here.parents[1] / "search" / "out"
def maxp(n):
    m, d = 1, 2
    while d * d <= n:
        while n % d == 0:
            m, n = d, n // d
        d += 1
    return max(m, n) if n > 1 else m
def isprime(n):
    return n > 1 and maxp(n) == n
rows = {}
dups = 0
for f in census.glob("ag_*_*.txt"):
    if int(f.stem.split("_")[1]) > 511:
        continue
    for l in f.read_text().splitlines():
        t = l.split()
        if not t:
            continue
        k = (int(t[0]), int(t[1])); v = (t[2], int(t[3]), int(t[4]), int(t[5]), int(t[6]))
        if k in rows:
            dups += 1
            assert rows[k] == v, (k, rows[k], v)
        rows[k] = v
missing = [(n, i) for n in range(1, 512) for i in range(1, int((census / f"nr_{n}.txt").read_text()) + 1) if (n, i) not in rows]
print("rows", len(rows), "dups", dups, "missing", len(missing))
flags = {}
for v in rows.values():
    flags[v[0]] = flags.get(v[0], 0) + 1
print("flags", flags)
bad_big = [k for k, v in rows.items() if v[0] == "big" and v[1] <= 511]
print("big rows with |Aut|<=511:", len(bad_big))
edge = {k: (v[2], v[3]) for k, v in rows.items() if v[0] == "ok" and v[1] <= 511}
bad_edge = [k for k in edge if edge[k] not in rows or edge[k][0] != rows[k][1]]
print("ok edges <=511 with bad target:", len(bad_edge))
mutual = [(a, b) for a, b in edge.items() if a != b and edge.get(b) == a]
print("mutual 2-cycles <=511:", mutual)
# general cycle detection in functional graph restricted to <=511
cyc = []
for s0 in edge:
    seen = []; x = s0
    while x in edge and x not in seen:
        seen.append(x); x = edge[x]
    if x in seen:
        c = seen[seen.index(x):]
        if len(c) > 1 and min(c) == s0:
            cyc.append(c)
print("nontrivial cycles <=511:", cyc)
fixed = sorted(k for k in edge if edge[k] == k)
print("fixed points:", fixed)
gap = sorted((n, i, v[1], v[1] // n, v[4]) for (n, i), v in rows.items()
             if v[0] in ("ok", "big") and v[1] > 511 and v[1] % n == 0 and isprime(v[1] // n))
with open(here / "O3_ver2_gap.txt", "w", newline="\n") as f:
    for r in gap:
        print(*r, file=f)
light = sorted((n, i, v[1]) for (n, i), v in rows.items()
               if v[0] in ("ok", "big") and 511 < v[1] <= n * maxp(v[1]))
print("gap", len(gap), "light", len(light))
K = 4
for k in range(K):
    with open(here / f"O3_ver2_light_{k}.txt", "w", newline="\n") as f:
        for r in light[k::K]:
            print(*r, file=f)

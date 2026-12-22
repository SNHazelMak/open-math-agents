"""Build candidate lists for the twisted searches from the certified Aut-graph data (search/out/ag_*.txt).

Part A (twisted graph, all members <= 511): non-cyclic K, Z(K) != 1, |K| <= 511, |Aut K| <= 511.
Part B (twisted 2-cycles K <-> L, |K| <= 200, |L| <= 2000): non-cyclic K, Z(K) != 1, |K| <= 200, |Aut K| <= 2000.
Cyclic K are added inside GAP (all n).  Writes C1_listA.g / C1_listB.g and a census line.
"""
import glob
import os

HERE = os.path.dirname(os.path.abspath(__file__))
AG = os.path.join(HERE, "..", "..", "search", "out")
rows = {}
for f in glob.glob(os.path.join(AG, "ag_*_*.txt")):
    for line in open(f):
        p = line.split()
        if len(p) != 7:
            continue
        n, i, flag, s = int(p[0]), int(p[1]), p[2], int(p[3])
        rows[(n, i)] = (flag, s)

nr = {}
for f in glob.glob(os.path.join(AG, "nr_*.txt")):
    n = int(os.path.basename(f)[3:-4])
    nr[n] = int(open(f).read().split()[0])
missing = [n for n in range(1, 512) if sum(1 for (a, _) in rows if a == n) != nr.get(n, -1)]
print("orders <=511 with incomplete ag data:", missing)

A = sorted((n, i, s) for (n, i), (fl, s) in rows.items() if n <= 511 and fl == "ok" and s <= 511)
B = sorted((n, i, s) for (n, i), (fl, s) in rows.items() if n <= 200 and fl in ("ok", "big") and s <= 2000)
nz = sum(1 for (n, i), (fl, s) in rows.items() if n <= 200 and fl in ("ok", "big"))
print(f"A: {len(A)} non-cyclic K<=511 with Z!=1, |Aut|<=511")
print(f"B: {len(B)} of {nz} non-cyclic K<=200 with Z!=1 have |Aut|<=2000")
for name, L in (("LISTA", A), ("LISTB", B)):
    with open(os.path.join(HERE, f"C1_{name.lower()}.g"), "w") as fh:
        fh.write(f"{name} := [\n" + ",\n".join(f"[{n},{i},{s}]" for n, i, s in L) + "];\n")

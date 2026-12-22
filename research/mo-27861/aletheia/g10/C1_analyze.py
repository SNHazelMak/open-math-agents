"""Analyse the C1 twisted searches (C1_check2_out_{A,B}_*.txt) and cross-check plain Aut edges against search/out/ag_*.txt."""
import glob
import os
import sys
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
AG = os.path.join(HERE, "..", "..", "search", "out")


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def tensor(tl, d):
    """prime-power list tl tensored with Z/d, as a sorted list (1s dropped)."""
    out = []
    for q in tl:
        (r, a), = factor(q).items()
        b = min(a, factor(d).get(r, 0))
        if b:
            out.append(r ** b)
    return sorted(out)


def parse_list(s):
    s = s.strip("[]")
    return [int(x) for x in s.split(",")] if s else []


def lines(part):
    for f in sorted(glob.glob(os.path.join(HERE, f"C1_check2_out_{part}_*.txt"))):
        for line in open(f):
            yield line.split()


def nodes_expected(listfile, capk, capf):
    txt = open(os.path.join(HERE, listfile)).read()
    n = txt.count("[") - 1
    cyc = 0
    for m in range(2, capk + 1):
        phi = sum(1 for k in range(1, m + 1) if gcd(k, m) == 1)
        if phi <= capf:
            cyc += 1
    return n + cyc


report = []
# ---------- Part A ----------
edges, done, errs, fin = [], set(), [], 0
for p in lines("A"):
    if not p:
        continue
    if p[0] == "E":
        edges.append(((int(p[1]), int(p[2])), parse_list(p[3]), int(p[4]), (int(p[5]), int(p[6])), int(p[7]), int(p[8])))
    elif p[0] == "D":
        done.add((int(p[1]), int(p[2])))
    elif p[0] == "ERR":
        errs.append(p)
    elif p[0] == "FINISHED":
        fin += 1
expA = nodes_expected("C1_lista.g", 511, 511)
report.append(f"Part A: nodes done {len(done)} / expected {expA}; workers finished {fin}; edges {len(edges)}; errors {len(errs)}")
# cross-check plain edges with ag data
ag = {}
for f in glob.glob(os.path.join(AG, "ag_*_*.txt")):
    for line in open(f):
        q = line.split()
        if len(q) == 7 and q[2] == "ok":
            ag[(int(q[0]), int(q[1]))] = (int(q[4]), int(q[5]))
mism = [e for e in edges if e[1] == [] and e[0] in ag and ag[e[0]] != e[3]]
chk = sum(1 for e in edges if e[1] == [] and e[0] in ag)
report.append(f"  plain edges cross-checked against ag data: {chk}, mismatches {len(mism)}")
adj = {}
for s, t, w, d, z, e in edges:
    adj.setdefault(s, set()).add(d)
twisted_fixed = sorted({(s, tuple(t)) for s, t, w, d, z, e in edges if s == d and t})
plain_fixed = sorted({s for s, t, w, d, z, e in edges if s == d and not t})
# Tarjan SCC (iterative)
index, low, onst, st, sccs, idx = {}, {}, set(), [], [], [0]
allv = set(adj) | {d for v in adj.values() for d in v}
for v0 in allv:
    if v0 in index:
        continue
    work = [(v0, iter(adj.get(v0, ())))]
    index[v0] = low[v0] = idx[0]; idx[0] += 1; st.append(v0); onst.add(v0)
    while work:
        v, it = work[-1]
        adv = False
        for w in it:
            if w not in index:
                index[w] = low[w] = idx[0]; idx[0] += 1; st.append(w); onst.add(w)
                work.append((w, iter(adj.get(w, ()))))
                adv = True
                break
            elif w in onst:
                low[v] = min(low[v], index[w])
        if adv:
            continue
        work.pop()
        if work:
            low[work[-1][0]] = min(low[work[-1][0]], low[v])
        if low[v] == index[v]:
            comp = []
            while True:
                w = st.pop(); onst.discard(w); comp.append(w)
                if w == v:
                    break
            sccs.append(comp)
big = [c for c in sccs if len(c) >= 2]
report.append(f"  vertices {len(allv)}, SCCs {len(sccs)}, SCCs with >= 2 vertices: {len(big)} {big[:5]}")
report.append(f"  plain fixed points (Aut K = K): {plain_fixed}")
report.append(f"  twisted fixed points F_T(K) = K, T != 1 ({len(twisted_fixed)}): {twisted_fixed}")
nt = sum(1 for e in edges if e[1])
report.append(f"  twisted edges (T != 1): {nt}; distinct sources {len({e[0] for e in edges})}")

# ---------- Part B ----------
doneB, P, hits, finB, errB = {}, [], [], 0, []
for p in lines("B"):
    if not p:
        continue
    if p[0] == "D":
        doneB[(int(p[1]), int(p[2]))] = (int(p[3]), int(p[4]))
    elif p[0] == "P":
        P.append(p)
    elif p[0] == "HIT":
        hits.append(p)
    elif p[0] == "FINISHED":
        finB += 1
    elif p[0] == "ERR":
        errB.append(p)
expB = nodes_expected("C1_listb.g", 200, 2000)
npairs = sum(v[0] for v in doneB.values())
report.append(f"Part B: K done {len(doneB)} / expected {expB}; workers finished {finB}; (K,B) pairs {npairs}; "
              f"passed Inn/divisibility filter (Aut L computed) {len(P)}; |Aut L| divides |K|: "
              f"{sum(1 for p in P if int(p[1]) % int(p[6]) == 0)}")
for h in hits:
    K = (int(h[1]), int(h[2])); B = parse_list(h[3]); A = parse_list(h[4]); L = (int(h[5]), int(h[6]))
    eK, eL = int(h[7]), int(h[8])
    d = gcd(eK, eL)
    triv = L == K
    compat = tensor(B, d) == tensor(A, d)
    report.append(f"  HIT K={K} B={B} L={L} A={A} eK={eK} eL={eL} L==K:{triv} compatible:{compat}")
nontriv = [h for h in hits if (int(h[5]), int(h[6])) != (int(h[1]), int(h[2]))]
report.append(f"  non-trivial 2-cycles (L != K): {len(nontriv)}")
print("\n".join(report))
if len(sys.argv) > 1:
    open(sys.argv[1], "w").write("\n".join(report) + "\n")

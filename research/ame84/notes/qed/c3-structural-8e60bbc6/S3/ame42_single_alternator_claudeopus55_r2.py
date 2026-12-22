"""AME(4,2), complexified: a single alternating sum that sews to a nonzero scalar (exact).

Every 3-pair diagram of the untwisted 4-site calculus is sewable (a ket has 4 wires and only 3
bras, so it shares >= 2 wires with some bra), and so is every 2-pair diagram.  Hence the sewing
rule alone assigns a value to each diagram.  This script
  (a) computes the value of every 2- and 3-pair diagram along EVERY admissible sewing order and
      checks that all orders agree (so each value is forced at any complex point);
  (b) evaluates every rank-two alternating sum (one site, three wires) with these values and
      lists those whose value is nonzero.
A nonzero value is a contradiction at any complex point (rank relations vanish identically).
Exact arithmetic (Fractions).  Usage: python ame42_single_alternator_claudeopus55_r2.py
"""
import itertools, json
from fractions import Fraction

n, d = 4, 2


def inv(a):
    r = [0] * len(a)
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


def sew(G, i, j):
    m = len(G[0]); k = sum(1 for s in range(n) if G[s][i] == j)
    out = []
    for s in range(n):
        row = list(G[s])
        if G[s][i] != j:
            src = inv(G[s])[j]
            row[src] = G[s][i]
        # delete ket i and bra j, relabel
        row2 = [row[a] for a in range(m) if a != i]
        row2 = [x - (x > j) for x in row2]
        out.append(tuple(row2))
    return tuple(out), Fraction(1, d ** (n - k))


memo = {}


def values(G):
    """Set of values obtained along all sewing orders."""
    if G in memo:
        return memo[G]
    m = len(G[0])
    if m == 0:
        return {Fraction(1)}
    res = set()
    for i in range(m):
        for j in range(m):
            k = sum(1 for s in range(n) if G[s][i] == j)
            if k >= (n + 1) // 2:
                H, f = sew(G, i, j)
                res |= {f * v for v in values(H)}
    if not res:
        res = {None}  # terminal
    memo[G] = res
    return res


def sgn(p):
    p = list(p); s = 1
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]; p[i], p[j] = p[j], p[i]; s = -s
    return s


if __name__ == "__main__":
    out = {}
    for m in (2, 3):
        perms = list(itertools.permutations(range(m)))
        allG = list(itertools.product(perms, repeat=n))
        nonconf = [G for G in allG if len(values(G)) != 1 or None in values(G)]
        out[f"m={m}"] = {"diagrams": len(allG), "terminal_or_order_dependent": len(nonconf)}
    m = 3
    perms = list(itertools.permutations(range(m)))
    nonzero = []
    for G in itertools.product(perms, repeat=n):
        for s in range(n):
            tot = Fraction(0)
            for p in itertools.permutations(range(3)):
                row = tuple(G[s][p[a]] for a in range(3))
                H = list(G); H[s] = row
                (v,) = values(tuple(H))
                tot += sgn(p) * v
            if tot:
                nonzero.append((G, s, tot))
    out["rank_relations_m3_total"] = 6 ** n * n
    out["rank_relations_m3_nonzero"] = len(nonzero)
    G, s, tot = nonzero[0]
    out["example"] = {"base_diagram_sigma_per_site": [list(p) for p in G], "site": s, "value": str(tot),
                      "terms": [{"perm": list(p), "sign": sgn(p),
                                 "diagram": [list(q) for q in (G[:s] + (tuple(G[s][p[a]] for a in range(3)),) + G[s + 1:])],
                                 "value": str(next(iter(values(G[:s] + (tuple(G[s][p[a]] for a in range(3)),) + G[s + 1:]))))}
                                for p in itertools.permutations(range(3))]}
    vals = sorted({str(t) for _, _, t in nonzero})
    out["distinct_nonzero_values"] = vals
    print(json.dumps(out, indent=1))

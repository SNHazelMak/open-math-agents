"""aletheia nogo-index12: small exact checks used in draft_1.md (independent of strategies/r5s2.py).

(A) Binary linear [z, a, >=5] codes: maximal a for z = 1..8 by brute force, and the Plotkin-sum bound used in the
    text (sum of weights of a binary [z,a] code = 2^(a-1) * #nonzero coordinates <= 2^(a-1) z).
(B) Group-structure tables (Lemma 2 / Cor. 3, 4 of the draft): X = Z4^a x Z2^c <= prod H_i with d(X) >= 5.
(B') Mixed stabilizer AME(8,4): |S| = 2^16 = |prod_T P_i|, isomorphism type of prod_T P_i over 4-sets T.
(B'') Mixed CWS base states on 7 sites (|S| = 2^14, 3-uniform): surviving z (remark in the draft).
(C) Mutually orthogonal Latin squares of order 4: maximal family size = 3 (exhaustive over all 576 squares).
(D) Pairwise complementary 2-dim subspaces of F_2^4: maximum 5 (exhaustive clique search).
(E) 7-qubit graph states: none is 3-uniform (exhaustive over all 2^21 labelled graphs).
(F) MacWilliams system for a self-dual additive (7, 2^7, >=4) code (information only).
(G) Delsarte LP bounds for mixed alphabets (numerical cross-checks, not used as proof steps).
Run:  py analysis\\aletheia_nogo-index12_checks.py
"""
import itertools
import sys
import time
from fractions import Fraction
from math import comb

import numpy as np

sys.stdout.reconfigure(line_buffering=True)
T0 = time.time()

# ------------------------------------------------------------------ (A)
maxdim = {}
for z in range(1, 9):
    best = 0
    for a in range(1, z + 1):
        found = False
        for gens in itertools.combinations(range(1, 2 ** z), a):
            words = {0}
            for g in gens:
                words |= {w ^ g for w in words}
            if len(words) == 2 ** a and min(bin(w).count("1") for w in words if w) >= 5:
                found = True
                break
        if found:
            best = a
        else:
            break
    maxdim[z] = best
print("[A] max dim of binary [z,a,>=5]:", maxdim)
assert maxdim == {1: 0, 2: 0, 3: 0, 4: 0, 5: 1, 6: 1, 7: 1, 8: 2}
# Plotkin-sum: a=2 needs 3*5 <= 2z, a=3 needs 7*5 <= 4z
print("[A] Plotkin-sum: a=2 needs z >= 7.5 ->", [z for z in range(1, 9) if 15 <= 2 * z],
      "; a=3 needs z >= 8.75 ->", [z for z in range(1, 9) if 35 <= 4 * z])


# ------------------------------------------------------------------ (B)
def g(z):
    return maxdim.get(z, 0)


def survivors(logsize):
    out = []
    for z in range(9):
        for a in range(logsize // 2 + 1):
            c = logsize - 2 * a
            if z == 0 and a > 0:                  # exponent 2
                continue
            if a + c > 8 - min(z, 4):             # |X[2]| <= |H_T[2]| for T with min(z,4) Z4-sites
                continue
            if a > g(z):                          # 2X is a binary [z, a, >=5] code
                continue
            if z == 8 and a + c > g(8):           # X[2] is a binary [8, a+c, >=5] code
                continue
            out.append((z, a, c))
    return out


sb, sc = survivors(7), survivors(6)
print("[B] |X| = 2^7 (index-2 group dual A): surviving (z,a,c):", sb)
print("[B] |X| = 2^6 (union dual B):          surviving (z,a,c):", sc)
assert sb == [(0, 0, 7), (1, 0, 7)] and sc == [(0, 0, 6), (1, 0, 6), (2, 0, 6)]

# (B') mixed stabilizer AME(8,4): log2 |(prod_T P_T)[2]| = 2 z_T + 4 (4 - z_T)
for z in range(9):
    vals = sorted({2 * zt + 4 * (4 - zt) for zt in
                   {sum(1 for i in T if i < z) for T in itertools.combinations(range(8), 4)}})
    print(f"[B'] z={z}: log2|S[2]| would have to equal each of {vals}",
          "-> contradiction" if len(vals) > 1 else "-> no contradiction from this count")
    assert (len(vals) > 1) == (1 <= z <= 7)

# (B'') mixed 3-uniform stabilizer states on 7 sites: |S| = 2^14 = Z4^a x Z2^c, 2a + c = 14,
#   S injects into prod_U P_i for every 4-set U  =>  14 - a <= 16 - 2 min(z,4)
#   2S is an additive code of length z over F_2^2 with d >= 4  =>  a <= 2 (z - 3) (Singleton), a = 0 if z <= 3
surv = []
for z in range(1, 7):
    lo = 2 * min(z, 4) - 2
    hi = 0 if z <= 3 else 2 * (z - 3)
    if lo <= hi:
        surv.append((z, lo, hi))
print("[B''] mixed 7-site 3-uniform stabilizer bases, 1<=z<=6: surviving (z, a_min, a_max):", surv)
assert [s[0] for s in surv] == [1, 6]

# ------------------------------------------------------------------ (C) MOLS(4)
perms = list(itertools.permutations(range(4)))
latin = []
for rows in itertools.product(perms, repeat=4):
    if all(len({rows[r][c] for r in range(4)}) == 4 for c in range(4)):
        latin.append(rows)
print(f"[C] Latin squares of order 4: {len(latin)}")
assert len(latin) == 576


def orth(A, B):
    return len({(A[r][c], B[r][c]) for r in range(4) for c in range(4)}) == 16


adj = {i: {j for j in range(len(latin)) if j != i and orth(latin[i], latin[j])} for i in range(len(latin))}
best = 0


def clique(cur, cand):
    global best
    best = max(best, len(cur))
    for v in sorted(cand):
        if v > (cur[-1] if cur else -1):
            clique(cur + [v], cand & adj[v])


clique([], set(range(len(latin))))
print(f"[C] maximum number of mutually orthogonal Latin squares of order 4: {best}")
assert best == 3

# ------------------------------------------------------------------ (D) partial spreads of PG(3,2)
lines = set()
for x in range(1, 16):
    for y in range(x + 1, 16):
        lines.add(frozenset({x, y, x ^ y}))
lines = sorted(lines, key=sorted)
best = 0


def clique2(cur, cand):
    global best
    best = max(best, len(cur))
    for i, v in enumerate(cand):
        clique2(cur + [v], [w for w in cand[i + 1:] if not (lines[v] & lines[w])])


clique2([], list(range(len(lines))))
print(f"[D] lines of PG(3,2): {len(lines)}; maximum set of pairwise disjoint (= complementary) lines: {best}")
assert len(lines) == 35 and best == 5

# ------------------------------------------------------------------ (E) 7-vertex graph states
t1 = time.time()
edges = list(itertools.combinations(range(7), 2))
G = np.arange(2 ** 21, dtype=np.uint32)
nbr = np.zeros((2 ** 21, 7), dtype=np.uint8)
for e, (i, j) in enumerate(edges):
    bit = ((G >> e) & 1).astype(np.uint8)
    nbr[:, i] |= bit << j
    nbr[:, j] |= bit << i
pc = np.array([bin(x).count("1") for x in range(128)], dtype=np.uint8)
bad = np.zeros(2 ** 21, dtype=bool)
for k in (1, 2, 3):
    for u in itertools.combinations(range(7), k):
        umask = sum(1 << v for v in u)
        Gu = np.zeros(2 ** 21, dtype=np.uint8)
        for v in u:
            Gu ^= nbr[:, v]
        bad |= pc[Gu | umask] <= 3
print(f"[E] 7-vertex graphs: {2**21}; 3-uniform graph states: {int((~bad).sum())} ({time.time()-t1:.1f}s)")
assert not (~bad).any()


# ------------------------------------------------------------------ (F) MacWilliams, self-dual additive (7,2^7,>=4)
def K(q, n, k, x):
    return sum((-1) ** j * (q - 1) ** (k - j) * comb(x, j) * comb(n - x, k - j) for j in range(k + 1))


n, q, M = 7, 4, 2 ** 7
unk = [4, 5, 6, 7]
rows, rhs = [], []
for k in (1, 2, 3):                                   # dual weights 1..3 vanish (self-dual, d >= 4)
    rows.append([Fraction(K(q, n, k, w)) for w in unk])
    rhs.append(-Fraction(K(q, n, k, 0)))
rows.append([Fraction(1)] * 4)
rhs.append(Fraction(M - 1))
# Gaussian elimination over Q
Aug = [r + [b] for r, b in zip(rows, rhs)]
for col in range(4):
    p = next(i for i in range(col, 4) if Aug[i][col] != 0)
    Aug[col], Aug[p] = Aug[p], Aug[col]
    Aug[col] = [x / Aug[col][col] for x in Aug[col]]
    for i in range(4):
        if i != col and Aug[i][col] != 0:
            Aug[i] = [a - Aug[i][col] * b for a, b in zip(Aug[i], Aug[col])]
sol = {w: Aug[i][4] for i, w in enumerate(unk)}
A = {0: Fraction(1), **sol}
Bfull = [sum(A[w] * K(q, n, k, w) for w in A) / M for k in range(n + 1)]
print("[F] self-dual (7,2^7,>=4): forced A_4..A_7 =", {w: str(v) for w, v in sol.items()},
      "; MacWilliams transform =", [str(b) for b in Bfull], "(nonnegative integers: the LP alone does NOT exclude it;",
      "the exclusion uses (E) or the literature)")

# ------------------------------------------------------------------ (G) numerical Delsarte LP bounds
from scipy.optimize import linprog  # noqa: E402


def lp(classes, d):
    W = list(itertools.product(*[range(nn + 1) for _, nn in classes]))
    idx = {w: i for i, w in enumerate(W)}
    Km = np.array([[np.prod([K(qq, nn, v[c], w[c]) for c, (qq, nn) in enumerate(classes)]) for w in W] for v in W],
                  float)
    bnds = [(0, None)] * len(W)
    bnds[idx[tuple(0 for _ in classes)]] = (1, 1)
    for w in W:
        if 0 < sum(w) < d:
            bnds[idx[w]] = (0, 0)
    r = linprog(-np.ones(len(W)), A_ub=-Km, b_ub=np.zeros(len(W)), bounds=bnds, method="highs")
    return -r.fun


for name, cl, need in [("F_4^8, d=5 (index-2 dual A, any z<=1)", [(4, 8)], 128),
                       ("F_2 x F_4^7, d=5 (union dual B, z=1)", [(2, 1), (4, 7)], 64),
                       ("F_2^2 x F_4^6, d=5 (union dual B, z=2)", [(2, 2), (4, 6)], 64)]:
    b = lp(cl, 5)
    print(f"[G] Delsarte LP max size {name}: {b:.4f}  (needed {need}: {'EXCLUDED' if b < need - 1e-6 else 'not excluded'})")
print(f"ALL CHECKS PASSED ({time.time()-T0:.1f}s)")

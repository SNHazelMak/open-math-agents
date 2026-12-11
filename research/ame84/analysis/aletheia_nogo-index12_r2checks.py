"""aletheia nogo-index12, draft 2: small exact checks added in response to verifier review 1.

[S]  sphere-count lower bound for the covering radius in Lemma C:  32 * |ball of radius 2 in (F_2^2)^7| < 4^7.
[W]  cyclic Weyl phases on C^4:  ZX = i XZ  and  (XZ)^4 = -I  (so +1-eigenvalue realizations need 8th-root scalars).
[K]  block-matrix lemma used for exhaustiveness: for m = 3,4 and r = 1,2, any two m x r binary matrices with the same
     column space are related by right multiplication by some g in GL(r,2) (checked over all pairs).
[P]  five pairwise trivially-intersecting 2-subspaces of F_2^4 exist and any such family covers F_2^4 \\ {0}
     (used in the mixed z=6 CWS lemma); also: maximum such family size is 5.
[H]  illustration of the z=6 lemma: the hexacode, as an additive code R <= (F_2^2)^6, is isotropic for the
     sitewise binary symplectic form, has dim 6 (so R = R^perp) and site distance 4, and every vector of (F_2^2)^6
     is within site distance 2 of R (covering radius <= 2), as the lemma's proof predicts for any such R.
Run:  py analysis\\aletheia_nogo-index12_r2checks.py   (output saved next to it as .out)
"""
import itertools
import math

import numpy as np

# ---------------------------------------------------------------- [S]
ball2 = 1 + 7 * 3 + math.comb(7, 2) * 9
print(f"[S] |ball_2| in (F_2^2)^7 = {ball2}; 32*|ball_2| = {32 * ball2} < 4^7 = {4 ** 7}: {32 * ball2 < 4 ** 7}"
      " -> covering radius of any (7,2^5) code is >= 3")
assert 32 * ball2 < 4 ** 7

# ---------------------------------------------------------------- [W]
X = np.roll(np.eye(4), 1, axis=0)           # X|x> = |x+1>
Z = np.diag([1j ** x for x in range(4)])     # Z|x> = i^x |x>
assert np.allclose(Z @ X, 1j * X @ Z)
XZ = X @ Z
print(f"[W] ZX = i XZ: True; (XZ)^4 = -I: {np.allclose(np.linalg.matrix_power(XZ, 4), -np.eye(4))}")
assert np.allclose(np.linalg.matrix_power(XZ, 4), -np.eye(4))


# ---------------------------------------------------------------- [K]
def colspace(M, m, r):
    cols = [sum(M[i][j] << (m - 1 - i) for i in range(m)) for j in range(r)]
    s = {0}
    for c in cols:
        s |= {v ^ c for v in s}
    return frozenset(s)


def gl(r):
    out = []
    for e in itertools.product((0, 1), repeat=r * r):
        g = [e[i * r:(i + 1) * r] for i in range(r)]
        det = g[0][0] if r == 1 else (g[0][0] * g[1][1] + g[0][1] * g[1][0]) % 2
        if det:
            out.append(g)
    return out


def mul(M, g, m, r):
    return tuple(tuple(sum(M[i][k] * g[k][j] for k in range(r)) % 2 for j in range(r)) for i in range(m))


for m in (3, 4):
    for r in (1, 2):
        mats = [tuple(tuple(e[i * r:(i + 1) * r]) for i in range(m)) for e in itertools.product((0, 1), repeat=m * r)]
        G = gl(r)
        bad = 0
        pairs = 0
        for A in mats:
            orb = {mul(A, g, m, r) for g in G}
            for B in mats:
                if colspace(A, m, r) == colspace(B, m, r):
                    pairs += 1
                    bad += B not in orb
        print(f"[K] m={m} r={r}: pairs with equal column space = {pairs}; not related by GL({r},2): {bad}")
        assert bad == 0

# ---------------------------------------------------------------- [P]
lines = set()
for a, b in itertools.combinations(range(1, 16), 2):
    lines.add(frozenset({a, b, a ^ b}))
lines = sorted(lines, key=sorted)
best = 0
fams5 = 0
cover_ok = True
for k in range(1, 7):
    for fam in itertools.combinations(lines, k):
        if all(not (x & y) for x, y in itertools.combinations(fam, 2)):
            best = max(best, k)
            if k == 5:
                fams5 += 1
                cover_ok &= set().union(*fam) == set(range(1, 16))
print(f"[P] 2-subspaces of F_2^4: {len(lines)}; max pairwise trivially-intersecting family: {best}; "
      f"families of size 5: {fams5}, all cover F_2^4\\{{0}}: {cover_ok}")
assert best == 5 and cover_ok

# ---------------------------------------------------------------- [H]
# F_4 = {0,1,w,w^2} encoded as ints 0..3 with bits (c0,c1) meaning c0*1 + c1*w; w^2 = 1 + w.
def f4mul(a, b):
    # (a0 + a1 w)(b0 + b1 w) = a0b0 + (a0b1 + a1b0) w + a1b1 w^2, w^2 = 1 + w
    a0, a1 = a >> 1 & 1, a & 1
    b0, b1 = b >> 1 & 1, b & 1
    c0 = (a0 & b0) ^ (a1 & b1)
    c1 = (a0 & b1) ^ (a1 & b0) ^ (a1 & b1)
    return c0 << 1 | c1


ONE, W = 0b10, 0b01
gen = [[ONE, 0, 0, ONE, W, W], [0, ONE, 0, W, ONE, W], [0, 0, ONE, W, W, ONE]]
words = set()
for coeffs in itertools.product(range(4), repeat=3):
    w = [0] * 6
    for c, row in zip(coeffs, gen):
        w = [x ^ f4mul(c, y) for x, y in zip(w, row)]
    words.add(tuple(w))
R = sorted(words)
dR = min(sum(1 for x in w if x) for w in R if any(w))


def symp(u, v):  # sitewise binary symplectic form on F_2^2
    return sum(((a >> 1) & (b & 1)) ^ ((a & 1) & (b >> 1)) for a, b in zip(u, v)) % 2


iso = all(symp(u, v) == 0 for u in R for v in R)
allv = list(itertools.product(range(4), repeat=6))
cov = max(min(sum(1 for a, b in zip(x, w) if a != b) for w in R) for x in allv)
print(f"[H] hexacode as additive code: |R| = {len(R)} (dim 6), site distance {dR}, symplectic-isotropic {iso}; "
      f"covering radius in (F_2^2)^6 = {cov}")
assert len(R) == 64 and dR == 4 and iso and cov <= 2
print("ALL CHECKS PASSED")

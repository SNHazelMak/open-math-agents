"""Falsification test (toy scale) for the extension step of L2 (proof_gpt63astra_r1.md).

Random rectangle rows e_x - e_y - e_u + e_v (x,y,u,v distinct) over n columns are kept
only when z0.row == H0 (mod M0) for a random z0, so a character g with g(row)=1 exists.
Then the proof's construction (nonzero r-minor of least 2-adic valuation, z_J =
(H/2^s) q^{-1} adj(A) 1 mod M with H = 2^r, M = 2^(r+1)) must satisfy row.z == H mod M
for every row. Exact integer arithmetic (sympy). Also checks the dyadic cancellation
claim: sum h(t) zeta^t == 0 iff h(t)==h(t+M/2), via exact reduction mod X^(M/2)+1.
"""
import itertools, random
from sympy import Matrix

random.seed(20261222)

def v2(x):
    x = abs(x); s = 0
    while x % 2 == 0:
        x //= 2; s += 1
    return s

def trial(n, m0, nrows):
    M0 = 2 ** m0; H0 = M0 // 2
    z0 = [random.randrange(M0) for _ in range(n)]
    rows = []
    tries = 0
    while len(rows) < nrows and tries < 20000:
        tries += 1
        x, y, u, v = random.sample(range(n), 4)
        row = [0] * n
        row[x] += 1; row[y] -= 1; row[u] -= 1; row[v] += 1
        if sum(a * b for a, b in zip(row, z0)) % M0 == H0:
            rows.append(row)
    if not rows:
        return None
    R = Matrix(rows)
    r = R.rank()
    best = None
    for I in itertools.combinations(range(len(rows)), r):
        for J in itertools.combinations(range(n), r):
            D = R.extract(list(I), list(J)).det()
            if D != 0 and (best is None or v2(D) < best[0]):
                best = (v2(D), I, J, D)
    s, I, J, D = best
    assert abs(D) <= 2 ** r and s <= r
    H = 2 ** r; M = 2 * H
    q = D // 2 ** s
    A = R.extract(list(I), list(J))
    zJ = (A.adjugate() * Matrix([1] * r)) * (H // 2 ** s) * pow(q % M, -1, M)
    z = [0] * n
    for idx, j in enumerate(J):
        z[j] = int(zJ[idx]) % M
    for row in rows:
        assert sum(a * b for a, b in zip(row, z)) % M == H, (rows, z)
    return r, s, len(rows)

stats = []
for t in range(300):
    n = random.randint(5, 8)
    res = trial(n, random.randint(2, 6), random.randint(3, 7))
    if res:
        stats.append(res)
print("extension trials passed:", len(stats))
print("max rank", max(s[0] for s in stats), "max s", max(s[1] for s in stats),
      "count with s>0:", sum(1 for s in stats if s[1] > 0))

# dyadic cancellation: reduce sum h(t) X^t modulo X^H + 1 exactly
def vanishes(h, M):
    H = M // 2
    c = [0] * H
    for t, ht in enumerate(h):
        if t < H: c[t] += ht
        else: c[t - H] -= ht
    return all(x == 0 for x in c)
bad = 0
for M in (2, 4, 8, 16):
    for _ in range(2000):
        h = [random.randint(0, 2) for _ in range(M)]
        if random.random() < 0.5:
            h = h[:M // 2] * 2
        antipodal = all(h[t] == h[(t + M // 2) % M] for t in range(M))
        # numeric cross-check of the exact reduction
        import cmath
        val = sum(h[t] * cmath.exp(2j * cmath.pi * t / M) for t in range(M))
        if vanishes(h, M) != antipodal or (abs(val) < 1e-9) != antipodal:
            bad += 1
print("dyadic cancellation mismatches:", bad)

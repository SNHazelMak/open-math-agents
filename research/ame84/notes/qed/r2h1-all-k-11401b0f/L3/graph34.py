"""Barrier check for L3: a full-support labelling passing the Lemma-2 histogram test on 34 of the 35 cuts.

F_4 = {0,1,w,w^2} with w^2 = w+1, encoded as 2-bit integers 0,1,2,3 (bit0 = coeff of 1, bit1 = coeff of w).
Gamma: symmetric 8x8 over F_4 with zero diagonal.  Labels (M = 2):
    f(x) = Tr( sum_{i<j} Gamma_ij x_i x_j ) in F_2,  Tr(u) = u + u^2  (Tr(0)=Tr(1)... see TR table)
The Lemma-2 test with M = 2 for a cut S|S^c is: H H^T = 256 I with H[a,b] = (-1)^{f(a,b)}.
Everything is integer arithmetic (exact).  Search is a seeded hill climb; the result is re-verified exactly.
"""
import itertools, sys, json
import numpy as np

MUL = np.zeros((4, 4), dtype=np.int64)
# multiplication table of F_4 in the basis (1, w): w^2 = w + 1
def fmul(a, b):
    # polynomials over F_2 mod w^2+w+1
    r = 0
    for i in range(2):
        if (b >> i) & 1:
            r ^= a << i
    if r & 4:
        r ^= 0b111
    return r
for a in range(4):
    for b in range(4):
        MUL[a, b] = fmul(a, b)
TR = np.array([fmul(u, u) ^ u for u in range(4)])  # absolute trace F_4 -> F_2, values in {0,1}
assert set(TR.tolist()) == {0, 1} and TR[0] == 0 and TR[1] == 0 and TR[2] == 1 and TR[3] == 1

CUTS = [S for S in itertools.combinations(range(8), 4) if 0 in S]  # 35 cuts (one orientation each)


def det4(Mt):
    # determinant-free invertibility over F_4 via Gaussian elimination
    A = [list(r) for r in Mt]
    n = len(A)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c]), None)
        if p is None:
            return False
        A[c], A[p] = A[p], A[c]
        inv = next(v for v in range(1, 4) if fmul(A[c][c], v) == 1)
        A[c] = [fmul(inv, v) for v in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [A[r][k] ^ fmul(f, A[c][k]) for k in range(n)]
    return True


def good_cuts(G):
    out = []
    for S in CUTS:
        T = [j for j in range(8) if j not in S]
        if det4([[G[i][j] for j in T] for i in S]):
            out.append(S)
    return out


def search(seed):
    rng = np.random.default_rng(seed)
    G = [[0] * 8 for _ in range(8)]
    for i in range(8):
        for j in range(i + 1, 8):
            G[i][j] = G[j][i] = int(rng.integers(4))
    best = len(good_cuts(G))
    for it in range(20000):
        i, j = sorted(rng.choice(8, 2, replace=False).tolist())
        old = G[i][j]
        G[i][j] = G[j][i] = int(rng.integers(4))
        s = len(good_cuts(G))
        if s >= best:
            best = s
        else:
            G[i][j] = G[j][i] = old
        if best >= 34:
            break
    return G, best


def labels(G):
    X = np.array(list(itertools.product(range(4), repeat=8)), dtype=np.int64)  # site 0 most significant
    acc = np.zeros(len(X), dtype=np.int64)
    for i in range(8):
        for j in range(i + 1, 8):
            if G[i][j]:
                acc ^= MUL[MUL[G[i][j], X[:, i]], X[:, j]]
    return TR[acc].reshape((4,) * 8)


def lemma2_test_M2(f, S):
    T = [j for j in range(8) if j not in S]
    H = (1 - 2 * np.transpose(f, list(S) + T).reshape(256, 256)).astype(np.int64)
    return bool(np.array_equal(H @ H.T, 256 * np.eye(256, dtype=np.int64)))


if __name__ == '__main__':
    for seed in range(200):
        G, best = search(seed)
        if best == 34:
            break
    print('seed', seed, 'graph-criterion good cuts', best)
    print('Gamma =', json.dumps(G))
    f = labels(G)
    passed = [S for S in CUTS if lemma2_test_M2(f, S)]
    failed = [S for S in CUTS if S not in passed]
    print('exact Lemma-2 (M=2) test passes on', len(passed), 'of 35 cuts; failing cuts:', failed)
    # the reverse orientation is automatic for square H (H H^T = 256 I  <=>  H^T H = 256 I) but check it too
    rev_ok = all(lemma2_test_M2(f, tuple(j for j in range(8) if j not in S)) for S in passed)
    print('reverse orientations of passing cuts also pass:', rev_ok)
    # permuting sites moves the failing cut to any prescribed cut: check one explicit transport
    target = (0, 1, 2, 3)
    if failed:
        S0 = failed[0]
        T0 = [j for j in range(8) if j not in S0]
        perm = list(S0) + T0  # new site k <- old site perm[k]
        g = np.transpose(f, perm)
        pg = [S for S in CUTS if lemma2_test_M2(g, S)]
        print('after site permutation', perm, ': passes', len(pg), 'cuts; failing:', [S for S in CUTS if S not in pg])

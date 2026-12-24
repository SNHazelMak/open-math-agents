"""(B0) Exact check of the local transposed-family identities (Pandya App. A) at d=4.

Integer 64x64 matrices on (C^4)^{(x)3}.  Gamma = transpose of copy three.
Verifies, for the letter convention of l2_reduction_check.py
(P(p)|y> = |x>, x[p[j]] = y[j]; r: 0->1->2->0, s = swap of copies 0,1):
  * Gamma fixes e, s and maps (r, r2, rs, r2s) -> (W V^T, V W^T, W W^T, V V^T);
  * Gamma(X') = (d+1)(I+s) - V+ V+^T,  Gamma(Y') = (d-1)(I-s) - V- V-^T,
    Gamma(A',B',C',D') = (V+V+^T, -V+V-^T, -V-V+^T, V-V-^T)  (coefficient rows
    of ../check_baseline.py, i.e. of Pandya App. A);
  * V+^T V+ = 2(d+1) I, V-^T V- = 2(d-1) I, s V+ = V+, s V- = -V-; ranks: Gamma(X') 36, Gamma(Y') 20;
  * the six Gamma(P(g)) are linearly independent (rank 6 as 4096-vectors).
Run: python -B l2_transposed_local_check.py
"""

import sys
from itertools import product
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import check_baseline as cb  # noqa: E402

d = 4
E, R, S = (0, 1, 2), (1, 2, 0), (1, 0, 2)


def mul(p, q):
    return tuple(p[q[j]] for j in range(3))


R2 = mul(R, R)
LETTERS = [E, R, R2, S, mul(R, S), mul(R2, S)]


def idx(t):
    return (t[0] * d + t[1]) * d + t[2]


def P(p):
    M = np.zeros((d ** 3, d ** 3), dtype=np.int64)
    for y in product(range(d), repeat=3):
        x = [0, 0, 0]
        for j in range(3):
            x[p[j]] = y[j]
        M[idx(x), idx(y)] = 1
    return M


def gamma(M):
    T = M.reshape((d,) * 6)               # (x0,x1,x2,y0,y1,y2)
    return T.transpose(0, 1, 5, 3, 4, 2).reshape(d ** 3, d ** 3)


V = np.zeros((d ** 3, d), dtype=np.int64)
for a in range(d):
    for b in range(d):
        V[idx((a, b, b)), a] = 1
Smat = P(S)
W = Smat @ V
Vp, Vm = V + W, V - W
I = np.eye(d ** 3, dtype=np.int64)
G = [gamma(P(p)) for p in LETTERS]

assert (G[0] == I).all() and (G[3] == Smat).all()
assert (G[1] == W @ V.T).all() and (G[2] == V @ W.T).all()
assert (G[4] == W @ W.T).all() and (G[5] == V @ V.T).all()
assert (Vp.T @ Vp == 2 * (d + 1) * np.eye(d, dtype=np.int64)).all()
assert (Vm.T @ Vm == 2 * (d - 1) * np.eye(d, dtype=np.int64)).all()
assert (Smat @ Vp == Vp).all() and (Smat @ Vm == -Vm).all()

forms = cb.forms(d, True)                 # rows X', Y', A', B', C', D'
ops = [sum(c * G[j] for j, c, _ in row) for row in forms]
assert (ops[0] == (d + 1) * (I + Smat) - Vp @ Vp.T).all()
assert (ops[1] == (d - 1) * (I - Smat) - Vm @ Vm.T).all()
assert (ops[2] == Vp @ Vp.T).all() and (ops[3] == -Vp @ Vm.T).all()
assert (ops[4] == -Vm @ Vp.T).all() and (ops[5] == Vm @ Vm.T).all()
# X^2 = c X with c = 2(d+-1) makes X/c an orthogonal projector; rank = trace / c (exact)
assert (ops[0] @ ops[0] == 2 * (d + 1) * ops[0]).all() and np.trace(ops[0]) == 2 * (d + 1) * 36
assert (ops[1] @ ops[1] == 2 * (d - 1) * ops[1]).all() and np.trace(ops[1]) == 2 * (d - 1) * 20
# exact integer rank of the 6 vectors (small integer entries; Gram determinant)
vecs = np.array([g.ravel() for g in G])
gram = vecs @ vecs.T
from fractions import Fraction  # noqa: E402


def det(M):
    M = [[Fraction(int(x)) for x in row] for row in M]
    n, D = len(M), Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if M[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            D = -D
        D *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for c in range(i, n):
                M[r][c] -= f * M[i][c]
    return D


assert det(gram) != 0
print("Gamma(e,r,r2,s,rs,r2s) = (I, WV^T, VW^T, s, WW^T, VV^T): verified")
print("Gamma of Pandya's X',Y',A',B',C',D' rows equal the stated Gram/projector forms: verified")
print("V+^T V+ = 10 I, V-^T V- = 6 I, sV+ = V+, sV- = -V-, rank Gamma(X') = 36, rank Gamma(Y') = 20")
print("Gram det of the six transposed permutations:", det(gram), "(nonzero)")
print("ALL TRANSPOSED LOCAL CHECKS PASSED")

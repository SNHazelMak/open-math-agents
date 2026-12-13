"""Common exact objects for the R-algebra transport test (L3, claudeopus55 r1).

R = D_0 P_(0 1 2 3) on (C^4)^{x4}: content of position j moves to j+1, then D on
position 0.  All matrices here have entries in Z[i]/small powers of 2, so the
weight-component Gram matrices are computed exactly with Python Fractions.
"""
from fractions import Fraction
from itertools import product
import numpy as np

D = np.diag([1, 1, -1, -1])


def perm_op(n, perm, d=4):
    """Operator moving the content of factor j to factor perm[j]."""
    N = d ** n
    P = np.zeros((N, N), dtype=np.int64)
    for x in product(range(d), repeat=n):
        y = [0] * n
        for j in range(n):
            y[perm[j]] = x[j]
        xi = int(np.ravel_multi_index(x, (d,) * n))
        yi = int(np.ravel_multi_index(tuple(y), (d,) * n))
        P[yi, xi] = 1
    return P


def local(op, site, n, d=4):
    M = np.array([[1]], dtype=np.int64)
    for j in range(n):
        M = np.kron(M, op if j == site else np.eye(d, dtype=np.int64))
    return M


def build_R():
    P = perm_op(4, [1, 2, 3, 0])
    return local(D, 0, 4) @ P


def weight_components(O):
    """Exact (rational complex as integer-scaled) weight components of a 4-site operator.

    O has integer (Gaussian) entries.  Returns dict w -> 256*Pi_w(O) as integer arrays
    (the factor 4^4 clears the 1/4 of each partial-trace projection).
    """
    T = O.reshape((4,) * 8)
    out = {w: np.zeros((256, 256), dtype=O.dtype) for w in range(5)}
    for mask in product((0, 1), repeat=4):
        X = T.copy() * 1
        scale_pow = 0
        for s in range(4):
            # p0_s(O) = I_s (x) tr_s(O)/4 ; (1-p0_s) = id - p0_s
            tr = np.trace(X, axis1=s, axis2=4 + s)  # removes both axes
            tr = np.expand_dims(np.expand_dims(tr, s), 4 + s)
            eye = np.eye(4, dtype=O.dtype).reshape(
                [4 if k in (s, 4 + s) else 1 for k in range(8)])
            p0 = tr * eye  # = 4 * p0_s(X)
            if mask[s]:
                X = 4 * X - p0
            else:
                X = p0
            scale_pow += 1
        w = sum(mask)
        out[w] += X.reshape(256, 256)
    return out  # each entry is 4^4 * Pi_w(O)


def gram_exact(vecs):
    """Exact Hermitian Gram <v_a, v_b> = tr(v_a^dag v_b) for integer complex arrays."""
    n = len(vecs)
    G = [[None] * n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            z = np.vdot(vecs[a], vecs[b])  # conj(first) . second
            re, im = int(round(z.real)), int(round(z.imag))
            assert abs(z.real - re) < 1e-6 and abs(z.imag - im) < 1e-6
            G[a][b] = (re, im)
    return G

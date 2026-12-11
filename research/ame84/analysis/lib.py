"""Throwaway structure-analysis helpers (STRUCTURE agent, round 1)."""
import itertools
import string
import sys

import numpy as np

sys.path.insert(0, '.')
from engine.core import Problem  # noqa: E402

# ---------------------------------------------------------------- F4 and reference states
F4_LOG = {1: 0, 2: 1, 3: 2}
F4_EXP = [1, 2, 3]


def f4mul(a, b):
    if a == 0 or b == 0:
        return 0
    return F4_EXP[(F4_LOG[a] + F4_LOG[b]) % 3]


def code_words(G):
    k, n = len(G), len(G[0])
    words = []
    for coeffs in itertools.product(range(4), repeat=k):
        w = [0] * n
        for c, row in zip(coeffs, G):
            for j in range(n):
                w[j] ^= f4mul(c, row[j])
        words.append(tuple(w))
    return words


def hexacode_state():
    # search a systematic [6,3,4]_4 (MDS) generator [I | A]
    for A in itertools.product(range(1, 4), repeat=9):
        A = np.array(A).reshape(3, 3)
        G = np.hstack([np.eye(3, dtype=int), A]).tolist()
        W = code_words(G)
        if min(sum(x != 0 for x in w) for w in W if any(w)) == 4:
            psi = np.zeros((4,) * 6, complex)
            for w in W:
                psi[w] = 1
            return psi / 8, G
    raise RuntimeError


def apply_site(psi, U, p):
    return np.moveaxis(np.tensordot(U, psi, axes=([1], [p])), 0, p)


def apply_local(psi, Us):
    for p, U in enumerate(Us):
        psi = apply_site(psi, U, p)
    return psi


def haar(d, rng):
    Z = (rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))) / np.sqrt(2)
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / abs(np.diag(R)))


def polar(A):
    W, _, Vh = np.linalg.svd(A)
    return W @ Vh


def env(a, b, p):
    """E[i,j] = sum_rest conj(a[..i..]) b[..j..] at site p."""
    ax = [q for q in range(a.ndim) if q != p]
    return np.tensordot(a.conj(), b, axes=(ax, ax))


# ---------------------------------------------------------------- LU-invariant quantities
def max_ipr(psi, rng, restarts=4, iters=300, init=None):
    """max over local unitaries of sum |psi|^4 (monotone polar ascent, convex in each U_p)."""
    n, d = psi.ndim, psi.shape[0]
    best, bestU = -1, None
    for r in range(restarts):
        if init is not None and r == 0:
            Us = [u.copy() for u in init]
        else:
            Us = [haar(d, rng) for _ in range(n)]
        cur = apply_local(psi, Us)
        last = 0
        for it in range(iters):
            for p in range(n):
                chi = apply_site(cur, Us[p].conj().T, p)
                g = abs(cur) ** 2 * cur
                rest = [q for q in range(n) if q != p]
                G = np.tensordot(g, chi.conj(), axes=(rest, rest))  # G[i,j] = sum g[i] conj(chi[j])
                Us[p] = polar(G)
                cur = apply_site(chi, Us[p], p)
            val = float((abs(cur) ** 4).sum())
            if val - last < 1e-12:
                break
            last = val
        if val > best:
            best, bestU = val, [u.copy() for u in Us]
    return best, bestU


def lu_overlap(psi, phi, rng, restarts=2, iters=200):
    """max over local U of |<psi| U phi>|."""
    n, d = psi.ndim, psi.shape[0]
    best = 0
    for r in range(restarts):
        Us = [np.eye(d, dtype=complex) if r == 0 else haar(d, rng) for _ in range(n)]
        cur = apply_local(phi, Us)
        last = 0
        for it in range(iters):
            for p in range(n):
                chi = apply_site(cur, Us[p].conj().T, p)
                E = env(psi, chi, p)  # <psi|U chi> = sum_ij conj? -> tr(U E^T)
                Us[p] = polar(E.T).conj().T
                cur = apply_site(chi, Us[p], p)
            val = abs(np.vdot(psi, cur))
            if val - last < 1e-10:
                break
            last = val
        best = max(best, val)
    return best


def inv3(psi, sig):
    """<psi^{x3}| (x)_p P_{sig_p} |psi^{x3}> for sig_p a permutation of the 3 copies."""
    n = psi.ndim
    L = iter(string.ascii_letters)
    idx = [[next(L) for _ in range(n)] for _ in range(3)]
    out = [[None] * n for _ in range(3)]
    for p in range(n):
        for c in range(3):
            out[sig[p][c]][p] = idx[c][p]
    spec = ','.join(''.join(x) for x in idx) + ',' + ','.join(''.join(x) for x in out) + '->'
    c = psi.conj()
    return np.einsum(spec, c, c, c, psi, psi, psi, optimize='greedy')


def weight_enumerator(psi):
    """Shor-Laflamme A_w via purities: B(S) = d^|S| tr rho_S^2, A(T) = sum_{S<=T} (-1)^{|T|-|S|} B(S)."""
    n, d = psi.ndim, psi.shape[0]
    psi = psi / np.linalg.norm(psi)
    B = {}
    for k in range(n + 1):
        for S in itertools.combinations(range(n), k):
            Sc = [j for j in range(n) if j not in S]
            M = psi.transpose(list(S) + Sc).reshape(d ** k, -1)
            if k <= n - k:
                R = M @ M.conj().T
            else:
                R = M.conj().T @ M
            B[S] = d ** k * np.vdot(R, R).real
    A = np.zeros(n + 1)
    for T, _ in B.items():
        val = 0
        for k in range(len(T) + 1):
            for S in itertools.combinations(T, k):
                val += (-1) ** (len(T) - k) * B[S]
        A[len(T)] += val
    return A

def inv3R(psi, R, sig):
    """tr[rho_R^{x3} (x)_{p in R} P_{sig_p}], bra of copy c at party p linked to ket of copy sig_p[c]."""
    n, d = psi.ndim, psi.shape[0]
    R = list(R)
    Rc = [q for q in range(n) if q not in R]
    M = psi.transpose(R + Rc).reshape(d ** len(R), -1)
    rho = (M @ M.conj().T).reshape((d,) * (2 * len(R)))
    L = iter(string.ascii_letters)
    ket = [[next(L) for _ in R] for _ in range(3)]
    bra = [[ket[sig[i][c]][i] for i in range(len(R))] for c in range(3)]
    spec = ','.join(''.join(ket[c]) + ''.join(bra[c]) for c in range(3)) + '->'
    return np.einsum(spec, rho, rho, rho, optimize='optimal')

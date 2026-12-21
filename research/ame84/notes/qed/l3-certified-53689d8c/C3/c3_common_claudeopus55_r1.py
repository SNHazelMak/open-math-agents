"""Shared NUMERICAL machinery for C3 screening (claudeopus55, round 1).

Literal conventions (as in L1/L2 and cutsubset_opt_claudeopus55_r1.py):
  * psi is a (4,)*8 tensor, axis j = physical site j, C order;
  * T = D_0 D_1 P_pi with pi = 0->4->2->6->0, 1->3->7->5->1, D = diag(1,1,-1,-1)
    applied at the destination sites 0 and 1;
  * halves A = (0,4,2,6), B = (1,3,7,5) (positions 0..3), U = 16 F_A(psi).
The flat slice of V_{-i} is parametrised exactly by eight 32x32 unitary blocks
W_j : H_j -> H_{j+6}, U = sum_j Q_{j+6} W_j Q_j^dagger, with Q_j an orthonormal
basis of ker(R - zeta^j) (zeta = exp(2 pi i/8), zeta^6 = -i).
"""
from itertools import combinations

import numpy as np

SHAPE = (4,) * 8
A = (0, 4, 2, 6)
B = (1, 3, 7, 5)
PI = [4, 3, 6, 7, 2, 1, 0, 5]
DS = np.array([1, 1, -1, -1])
ZETA = np.exp(2j * np.pi / 8)
M_SHIFT = 6  # -i = zeta^6

TESTS = ("0123", "0124", "0126", "0127", "0134", "0135",
         "0136", "0145", "0147", "0235", "0236", "0367")
E = ("0123", "0124", "0126", "0127", "0135", "0147", "0235", "0236")
I0 = E + ("0134", "0367")
I1 = E + ("0136", "0145")
# Exactly feasible ten-orbit controls (graph witnesses failing the complementary pair,
# L3/transport_verify_r1.out): E plus the pair NOT failed by the witness.
CONTROLS = {
    "E+0136+0367": E + ("0136", "0367"),   # witness fails 0134,0145
    "E+0134+0136": E + ("0134", "0136"),   # witness fails 0145,0367
    "E+0145+0367": E + ("0145", "0367"),   # witness fails 0134,0136
    "E+0134+0145": E + ("0134", "0145"),   # witness fails 0136,0367
}
CUTS35 = ["".join(map(str, c)) for c in combinations(range(8), 4) if 0 in c]


def T_physical(psi):
    """Literal T on a flattened physical vector."""
    d = np.indices(SHAPE).reshape(8, -1)
    y = np.empty_like(d)
    for j in range(8):
        y[PI[j]] = d[j]
    tgt = np.ravel_multi_index(y, SHAPE)
    sign = DS[y[0]] * DS[y[1]]
    out = np.zeros_like(psi)
    out[tgt] = sign * psi
    return out


def half_R():
    """R on a half-word with axes (pos0,pos1,pos2,pos3), C order: content of position
    p moves to p+1 (mod 4), then D acts at position 0."""
    R = np.zeros((256, 256))
    for w in range(256):
        d = np.unravel_index(w, (4,) * 4)
        e = (d[3], d[0], d[1], d[2])
        R[np.ravel_multi_index(e, (4,) * 4), w] = DS[e[0]]
    return R


def spectral_bases(R):
    Qs = []
    Rk = [np.linalg.matrix_power(R, k) for k in range(8)]
    for j in range(8):
        P = sum(ZETA ** (-j * k) * Rk[k] for k in range(8)) / 8
        u, s, _ = np.linalg.svd(P)
        assert np.sum(s > 0.5) == 32 and np.all((s > 0.5) | (s < 1e-9))
        Qs.append(u[:, :32])
    Q = np.concatenate(Qs, axis=1)
    assert np.allclose(Q.conj().T @ Q, np.eye(256), atol=1e-12)
    for j in range(8):
        assert np.allclose(R @ Qs[j], ZETA ** j * Qs[j], atol=1e-12)
    return Qs


R = half_R()
QS = spectral_bases(R)
PERM_A = list(A) + list(B)  # physical axes -> (A positions, B positions)


QALL = np.ascontiguousarray(np.concatenate(QS, axis=1))
QALLH = np.ascontiguousarray(QALL.conj().T)


def _blk(j):
    return slice(32 * j, 32 * j + 32)


def U_from_blocks(W):
    Wb = np.zeros((256, 256), complex)
    for j in range(8):
        Wb[_blk((j + M_SHIFT) % 8), _blk(j)] = W[j]
    return QALL @ Wb @ QALLH


def blocks_from_U(U):
    Wb = QALLH @ np.ascontiguousarray(U) @ QALL
    return [Wb[_blk((j + M_SHIFT) % 8), _blk(j)].copy() for j in range(8)]


def psi_from_U(U):
    """Physical tensor (unnormalised by 16) from U = 16 F_A(psi)."""
    t = U.reshape(SHAPE)  # axes = A positions then B positions
    return t.transpose(np.argsort(PERM_A))


def U_from_psi(psi):
    return psi.reshape(SHAPE).transpose(PERM_A).reshape(256, 256)


def cut_perm(c):
    C = [int(ch) for ch in c]
    return C + [j for j in range(8) if j not in C]


def cut_errors_sq(psi, cuts):
    """e_C^2 = ||M M^dag - I||_F^2/256, M = 16 F_C(psi/||psi||)."""
    p = psi / np.linalg.norm(psi) * 16
    t = p.reshape(SHAPE)
    out = []
    for c in cuts:
        M = t.transpose(cut_perm(c)).reshape(256, 256)
        G = M @ M.conj().T - np.eye(256)
        out.append(np.vdot(G, G).real / 256)
    return np.array(out)


def f_and_grad_U(U, cuts):
    """F(U) = sum_C e_C^2 for the tensor of U (assumed unitary, so ||psi|| = 1 with psi = U/16).
    Returns F and the Riesz gradient wrt Re<.,.> on U."""
    t = U.reshape(SHAPE).transpose(np.argsort(PERM_A))  # physical tensor, = 16 psi
    F = 0.0
    g = np.zeros(SHAPE, complex)
    for c in cuts:
        perm = cut_perm(c)
        M = t.transpose(perm).reshape(256, 256)
        G = M @ M.conj().T - np.eye(256)
        F += np.vdot(G, G).real / 256
        gM = 4 * (G @ M) / 256
        g += gM.reshape(SHAPE).transpose(np.argsort(perm))
    gU = g.transpose(PERM_A).reshape(256, 256)
    return F, gU


def haar(n, rng):
    z = (rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))) / np.sqrt(2)
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / np.abs(np.diag(r)))


def skew(X):
    return (X - X.conj().T) / 2


class CayleyProblem:
    """Minimise F over U(32)^8 via W_j = W0_j (I-X_j)^{-1}(I+X_j), X_j skew-Hermitian."""

    def __init__(self, cuts, W0):
        self.cuts = list(cuts)
        self.W0 = [w.copy() for w in W0]

    def unpack(self, x):
        z = x[:8 * 1024].reshape(8, 32, 32) + 1j * x[8 * 1024:].reshape(8, 32, 32)
        return [skew(z[j]) for j in range(8)]

    def blocks(self, x):
        Xs = self.unpack(x)
        I = np.eye(32)
        Ws, As = [], []
        for j in range(8):
            Ainv = np.linalg.inv(I - Xs[j])
            Ws.append(self.W0[j] @ Ainv @ (I + Xs[j]))
            As.append(Ainv)
        return Ws, As

    def fg(self, x):
        Ws, As = self.blocks(x)
        U = U_from_blocks(Ws)
        F, gU = f_and_grad_U(U, self.cuts)
        gW = blocks_from_U(gU)
        gx = np.zeros((8, 32, 32), complex)
        for j in range(8):
            a = As[j]
            gx[j] = skew(2 * a.conj().T @ self.W0[j].conj().T @ gW[j] @ a.conj().T)
        return F, np.concatenate([gx.real.ravel(), gx.imag.ravel()])


def name_set(cuts):
    return ",".join(cuts)

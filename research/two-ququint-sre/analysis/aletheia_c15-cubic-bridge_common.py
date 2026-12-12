"""Shared float model for c15-cubic-bridge (diagnostics only; nothing here is a proof step).

Conventions as in c14 draft_2 section 1:
  D_z = D_{a1,b1} (x) D_{a2,b2},  z = (a1, a2, b1, b2) in F_5^4,  D_{a,b} = w^{3ab} X^a Z^b,
  [z, w] = z0 w2 + z1 w3 - z2 w0 - z3 w1,  d(z) = tr(rho D_z),  rho = (1/25) sum_z d(z) D_z^dagger.
Flat Hermitian trace-one sigma: d(0) = 1, d(z) = r e^{i theta_z} (z != 0), theta_{-z} = -theta_z, r = 26^{-1/2}.
"""
import os

for _v in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

from itertools import product

import numpy as np

OM = np.exp(2j * np.pi / 5)
R = 26 ** -0.5
Fz = list(product(range(5), repeat=4))          # z = (a1, a2, b1, b2)
ZI = {z: i for i, z in enumerate(Fz)}


def neg(z):
    return tuple((-u) % 5 for u in z)


def sympl(z, w):
    return (z[0] * w[2] + z[1] * w[3] - z[2] * w[0] - z[3] * w[1]) % 5


X1 = np.roll(np.eye(5), 1, axis=0)              # X|x> = |x+1>
Z1 = np.diag(OM ** np.arange(5))


def D1(a, b):
    return OM ** (3 * a * b % 5) * np.linalg.matrix_power(X1, a) @ np.linalg.matrix_power(Z1, b)


DALL = np.array([np.kron(D1(z[0], z[2]), D1(z[1], z[3])) for z in Fz])   # (625, 25, 25)
DFLAT = DALL.reshape(625, 625)
DDAG = np.conj(np.transpose(DALL, (0, 2, 1)))

# representatives of the 312 pairs {z, -z}
REPS = [z for z in Fz[1:] if ZI[z] < ZI[neg(z)]]
assert len(REPS) == 312
REP_I = np.array([ZI[z] for z in REPS])
NEG_I = np.array([ZI[neg(z)] for z in REPS])

# displaced parities A_w = (1/25) sum_z w^{[w,z]} D_z ; f(w) = tr(sigma A_w)
SYM = np.array([[sympl(w, z) for z in Fz] for w in Fz])
CHI = OM ** SYM                                   # CHI[w, z]


def d_from_theta(th):
    d = np.zeros(625, complex)
    d[0] = 1.0
    e = R * np.exp(1j * th)
    d[REP_I] = e
    d[NEG_I] = np.conj(e)
    return d


def sigma_from_d(d):
    # rho = (1/25) sum d(z) D_z^dagger
    return np.tensordot(d, DDAG, axes=(0, 0)) / 25


def d_from_sigma(s):
    # d(z) = tr(s D_z) = sum_ij s_ji D_z,ij
    return DFLAT @ s.T.reshape(625)


def cubic_and_grad(th):
    d = d_from_theta(th)
    s = sigma_from_d(d)
    s2 = s @ s
    val = np.trace(s2 @ s).real
    # s_z = tr(s2 D_z^dagger) = sum_ij s2_ij conj(D_z)_ij
    sz = np.conj(DFLAT) @ s2.reshape(625)
    e = np.exp(1j * th)
    g = -(6 * R / 25) * np.imag(e * sz[REP_I])
    return val, g


def fvals(d):
    """f(w) = tr(sigma A_w) = (1/25) sum_z w^{[w,z]} d(z)."""
    return (CHI @ d).real / 25


def flat_replacement(psi, rng=None):
    psi = psi / np.linalg.norm(psi)
    rho = np.outer(psi, np.conj(psi))
    d = d_from_sigma(rho)
    th = np.angle(d[REP_I])
    small = np.abs(d[REP_I]) < 1e-9
    if rng is not None:
        th[small] = rng.uniform(0, 2 * np.pi, small.sum())
    return th, d


def alltop():
    psi = np.zeros(25, complex)
    for a in range(5):
        for b in range(5):
            re = (a ** 3 + 6 * a * b * b) % 5
            psi[5 * a + b] = OM ** ((2 * re) % 5)
    return psi / np.linalg.norm(psi)


def purity(psi):
    psi = psi / np.linalg.norm(psi)
    d = d_from_sigma(np.outer(psi, np.conj(psi)))
    return float((np.abs(d) ** 4).sum() / 25)

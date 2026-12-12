"""Stabilizer-state moments for two ququints.

Builds the 156 Lagrangian subspaces L of F_5^4, the 3900 stabilizer states as the joint eigenprojectors
Pi_{L,chi} = (1/25) sum_{z in L} chi(z) W_z (W_z = tau^{-u.v} X^u Z^v, tau = omega^3 = omega^{1/2}),
and tests whether P(psi) is affine in m4(psi) = sum_{L,chi} <psi|Pi|psi>^4 (Gross-Nezami-Walter t=4 commutant).

  py -m analysis.stab_moments
"""
from __future__ import annotations

import itertools

import numpy as np

from engine.core import purity, random_state, alltop_f25, local_min, D, N, OMEGA

TAU = OMEGA ** 3  # 2^{-1} = 3 mod 5


def symp(z, w):
    return (z[2] * w[0] + z[3] * w[1] - z[0] * w[2] - z[1] * w[3]) % D  # [z,w] = v.u' - u.v'


def weyl(z):
    """W_z = tau^{-u.v} X^u Z^v on C^25, u=(z0,z1), v=(z2,z3); X^u|x> = |x+u>, Z^v|x> = omega^{v.x}|x>."""
    u, v = z[:2], z[2:]
    W = np.zeros((N, N), complex)
    for a in range(D):
        for b in range(D):
            x = a * D + b
            y = ((a + u[0]) % D) * D + (b + u[1]) % D
            W[y, x] = OMEGA ** ((v[0] * a + v[1] * b) % D)
    return TAU ** (-(u[0] * v[0] + u[1] * v[1]) % D) * W


def lagrangians():
    pts = [np.array(p) for p in itertools.product(range(D), repeat=4) if any(p)]
    seen, out = set(), []
    for z in pts:
        for w in pts:
            if symp(z, w) != 0:
                continue
            S = {tuple((a * z + b * w) % D) for a in range(D) for b in range(D)}
            if len(S) != 25:
                continue
            key = frozenset(S)
            if key not in seen:
                seen.add(key)
                out.append((z, w))
    return out


def build():
    Ls = lagrangians()
    assert len(Ls) == 156, len(Ls)
    Wcache = {}
    projs = []
    for z, w in Ls:
        Wz_, Ww_ = weyl(z), weyl(w)
        Wab = {(a, b): np.linalg.matrix_power(Wz_, a) @ np.linalg.matrix_power(Ww_, b) for a in range(D) for b in range(D)}
        for c1 in range(D):
            for c2 in range(D):
                Pm = np.zeros((N, N), complex)
                for a in range(D):
                    for b in range(D):
                        # chi(a z + b w) = omega^{a c1 + b c2}; W_z^a W_w^b is a genuine representation of L
                        Pm += OMEGA ** ((a * c1 + b * c2) % D) * Wab[(a, b)]
                Pm /= 25
                projs.append(Pm)
    projs = np.array(projs)
    # sanity: rank-1 projectors
    e = np.linalg.eigvalsh(projs[0])
    assert np.allclose(sorted(e)[-1], 1) and np.allclose(sorted(e)[:-1], 0), e
    vecs = np.array([np.linalg.eigh(Pm)[1][:, -1] for Pm in projs])
    return vecs


def moments(vecs, psi):
    p = np.abs(vecs.conj() @ psi) ** 2
    return p, (p ** 2).sum(), (p ** 3).sum(), (p ** 4).sum()


if __name__ == "__main__":
    vecs = build()
    np.save("analysis/stab_states.npy", vecs)
    rng = np.random.default_rng(0)
    rows = []
    for k in range(40):
        psi = random_state(rng) if k < 30 else local_min(random_state(rng))[1]
        p, m2, m3, m4 = moments(vecs, psi)
        rows.append((purity(psi), m2, m3, m4))
    rows = np.array(rows)
    A = np.c_[rows[:, 3], np.ones(len(rows))]
    coef, res, *_ = np.linalg.lstsq(A, rows[:, 0], rcond=None)
    print("m2 range (2-design => const):", rows[:, 1].min(), rows[:, 1].max())
    print("fit P = a*m4 + b:", coef, "max resid", np.abs(A @ coef - rows[:, 0]).max())
    psi = alltop_f25()
    p, m2, m3, m4 = moments(vecs, psi)
    print("Alltop: P", purity(psi), "m4", m4, "pred", coef @ [m4, 1], "distinct p:", np.unique(np.round(p, 8)))

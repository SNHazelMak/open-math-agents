"""Stabilizer purity of two ququints: P(psi) = (1/25) sum_{u,v in F_5^2} |<psi|W_{u,v}|psi>|^4.

State convention: psi is a complex vector of length 25, index x = 5*x1 + x2 for x = (x1, x2) in F_5^2.
c[u, v] = sum_x conj(psi(x+u)) omega^{v.x} psi(x)  (exactly the problem statement's inner sum).
Target: P >= 49/625 = TARGET for every normalized psi (conjecture). Trivial bound: P >= 1/13.
"""
from __future__ import annotations

import numpy as np

D = 5
N = D * D
TARGET = 49 / 625
TRIVIAL = 1 / 13
OMEGA = np.exp(2j * np.pi / D)

_pts = np.array([(a, b) for a in range(D) for b in range(D)])
_idx = lambda a, b: (a % D) * D + (b % D)
SHIFT = np.array([[_idx(x[0] + u[0], x[1] + u[1]) for x in _pts] for u in _pts])      # SHIFT[u, x] = x + u
SHIFTNEG = np.array([[_idx(x[0] - u[0], x[1] - u[1]) for x in _pts] for u in _pts])   # SHIFTNEG[u, y] = y - u
DOT = (_pts @ _pts.T) % D                                                               # DOT[v, x] = v.x
OM = OMEGA ** DOT                                                                       # OM[v, x] = omega^{v.x}
_R = np.arange(N)[:, None]


def normalize(psi):
    psi = np.asarray(psi, dtype=complex).ravel()
    return psi / np.linalg.norm(psi)


def char(psi):
    """c[u, v] (25 x 25) for an (unnormalized) vector psi."""
    f = np.conj(psi[SHIFT]) * psi[None, :]   # f[u, x]
    return f @ OM.T                          # c[u, v] = sum_x f[u, x] omega^{v.x}


def purity(psi):
    """P(psi / |psi|)."""
    psi = np.asarray(psi, dtype=complex).ravel()
    n2 = np.vdot(psi, psi).real
    c = char(psi)
    return float((np.abs(c) ** 4).sum() / 25 / n2 ** 4)


def value_and_grad(x):
    """Objective F(psi) = P(psi)/|psi|^8 on R^50 (re, im) and its real gradient."""
    psi = x[:N] + 1j * x[N:]
    n2 = float(np.vdot(psi, psi).real)
    c = char(psi)
    a2 = np.abs(c) ** 2
    P = float((a2 ** 2).sum() / 25)
    Dm = a2 * np.conj(c)                     # |c|^2 conj(c)
    A = Dm @ OM                              # A[u, x] = sum_v Dm[u, v] omega^{v.x}
    t1 = (A * psi[None, :])[_R, SHIFTNEG].sum(0)          # sum_u A[u, y-u] psi(y-u)
    t2 = (np.conj(A) * psi[SHIFT]).sum(0)                 # sum_u conj(A[u, y]) psi(y+u)
    dPdconj = (2 / 25) * (t1 + t2)
    F = P / n2 ** 4
    dF = dPdconj / n2 ** 4 - 4 * P * psi / n2 ** 5
    g = 2 * dF
    return F, np.concatenate([g.real, g.imag])


def to_x(psi):
    psi = np.asarray(psi, dtype=complex).ravel()
    return np.concatenate([psi.real, psi.imag])


def to_psi(x):
    return normalize(x[:N] + 1j * x[N:])


def local_min(psi0, gtol=1e-12, maxiter=5000):
    """L-BFGS polish of P from psi0; returns (P, psi)."""
    from scipy.optimize import minimize
    r = minimize(value_and_grad, to_x(normalize(psi0)), jac=True, method="L-BFGS-B",
                 options={"maxiter": maxiter, "gtol": gtol, "ftol": 1e-16, "maxcor": 30})
    psi = to_psi(r.x)
    return purity(psi), psi


def random_state(rng):
    return normalize(rng.normal(size=N) + 1j * rng.normal(size=N))


def alltop_f25():
    """Alltop state psi(x) = omega^{tr(x^3)}/5 over F_25 = F_5[t]/(t^2 - 2) (2 is a non-square mod 5).
    Gives P = 49/625 (the conjectured minimum)."""
    psi = np.zeros(N, complex)
    for a in range(D):
        for b in range(D):
            # (a + b t)^3 with t^2 = 2: a^3 + 3a^2 b t + 3 a b^2 t^2 + b^3 t^3 = (a^3 + 6ab^2) + (3a^2 b + 2 b^3) t
            re = (a ** 3 + 6 * a * b * b) % D
            tr = (2 * re) % D  # tr(r + s t) = 2r since tr(t) = 0
            psi[_idx(a, b)] = OMEGA ** tr
    return normalize(psi)


def lagrangian_flatness(psi, tol=1e-9):
    """Number of nonzero (u,v) with |c|^2 < tol, and the distinct |c|^2 values (rounded)."""
    c = char(normalize(psi))
    a2 = np.abs(c) ** 2
    zeros = int((a2 < tol).sum())
    vals = np.unique(np.round(a2.ravel(), 6))
    return zeros, vals

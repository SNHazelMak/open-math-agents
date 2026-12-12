"""LU-twisted symmetry ansatz for AME(8,4).

T = D . P_pi with P_pi mapping site j to site pi(j) and D a diagonal local unitary on chosen sites
(gauge-fixed form of any (x)U_i P_pi, see notebook). Subspace V(pi, D, mu) = {psi : T psi = mu psi},
built from orbits of computational words, so psi = expand(c) with an orthonormal orbit basis.
"""
from __future__ import annotations

import math
import os
import sys

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "3")

import numpy as np
from scipy.linalg.blas import zherk, zhemm

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, ROOT)
from engine.core import Problem  # noqa: E402

N, Dl = 8, 4
PB = Problem(N, Dl)
SHAPE = PB.shape
DIM = Dl ** N

G3 = [5, 2, 3, 1, 4, 7, 6, 0]          # (0 5 7)(1 2 3): pi[j] = image of site j
G2 = [2, 7, 0, 5, 6, 3, 4, 1]          # (0 2)(1 7)(3 5)(4 6)


def compose(p, q):
    """(p o q)[j] = p[q[j]] (apply q first)."""
    return [p[q[j]] for j in range(len(q))]


H6 = compose(G3, G2)                    # type (6,2): (0 3 7 2 5 1)(4 6)


def cycles(pi):
    seen, out = set(), []
    for s in range(len(pi)):
        if s in seen:
            continue
        c, t = [], s
        while t not in seen:
            seen.add(t)
            c.append(t)
            t = pi[t]
        out.append(c)
    return out


def apply_perm(psi, pi):
    """P_pi psi: site j content moves to site pi(j)."""
    inv = np.argsort(pi)
    return np.transpose(psi.reshape(SHAPE), inv)


def apply_local(psi, ops):
    """ops: dict site -> 4x4 matrix."""
    x = psi.reshape(SHAPE)
    for s, U in ops.items():
        x = np.moveaxis(np.tensordot(U, x, axes=([1], [s])), 0, s)
    return x


class Subspace:
    def __init__(self, pi, diag, mu):
        """diag: dict site -> length-4 phases (applied after the permutation). mu: eigenvalue."""
        self.pi, self.diag, self.mu = list(pi), {k: np.asarray(v, complex) for k, v in diag.items()}, complex(mu)
        idx = np.arange(DIM).reshape(SHAPE)
        tau = apply_perm(idx, self.pi).ravel()           # (P psi)[y] = psi[tau[y]]  => P|tau[y]> = |y>
        fwd = np.empty(DIM, dtype=np.int64)
        fwd[tau] = np.arange(DIM)                         # P|x> = |fwd[x]>
        digits = np.array(np.unravel_index(np.arange(DIM), SHAPE))
        ph = np.ones(DIM, complex)
        for s, d in self.diag.items():
            ph *= d[digits[s]]
        phi = ph[fwd]                                      # T|x> = phi[x] |fwd[x]>
        orbit = -np.ones(DIM, dtype=np.int64)
        coef = np.zeros(DIM, complex)
        keep_ids, nid = [], 0
        for x0 in range(DIM):
            if orbit[x0] >= 0:
                continue
            xs, a = [x0], [1.0 + 0j]
            x = x0
            while True:
                y = fwd[x]
                if y == x0:
                    total = a[-1] * phi[x] / self.mu
                    break
                a.append(a[-1] * phi[x] / self.mu)
                xs.append(y)
                x = y
            ok = abs(total - 1) < 1e-9
            orbit[xs] = nid if ok else -2
            if ok:
                coef[xs] = np.array(a) / math.sqrt(len(xs))
                nid += 1
        self.orbit, self.coef, self.dim = orbit, coef, nid
        self.mask = orbit >= 0
        self.oid = orbit[self.mask]
        self.w = coef[self.mask]

    def expand(self, c):
        psi = np.zeros(DIM, complex)
        psi[self.mask] = self.w * c[self.oid]
        return psi

    def reduce(self, g):
        """Adjoint of expand (orthonormal basis => also the projection coefficients)."""
        v = np.conj(self.w) * g[self.mask]
        return np.bincount(self.oid, v.real, self.dim) + 1j * np.bincount(self.oid, v.imag, self.dim)

    def T(self, psi):
        x = apply_perm(psi, self.pi)
        return apply_local(x, {s: np.diag(d) for s, d in self.diag.items()}).ravel()


class Orbits:
    """Orbit data of the monomial T = D P_pi; Subspace for any mu built vectorised."""
    def __init__(self, pi, diag):
        self.pi, self.diag = list(pi), {k: np.asarray(v, complex) for k, v in diag.items()}
        idx = np.arange(DIM).reshape(SHAPE)
        tau = apply_perm(idx, self.pi).ravel()
        fwd = np.empty(DIM, dtype=np.int64)
        fwd[tau] = np.arange(DIM)
        digits = np.array(np.unravel_index(np.arange(DIM), SHAPE))
        ph = np.ones(DIM, complex)
        for s, d in self.diag.items():
            ph *= d[digits[s]]
        phi = ph[fwd]
        oid = -np.ones(DIM, dtype=np.int64)
        pos = np.zeros(DIM, dtype=np.int64)
        cum = np.ones(DIM, complex)
        lens, tot = [], []
        for x0 in range(DIM):
            if oid[x0] >= 0:
                continue
            x, k, a = x0, 0, 1.0 + 0j
            n = len(lens)
            while True:
                oid[x], pos[x], cum[x] = n, k, a
                a = a * phi[x]
                k += 1
                x = fwd[x]
                if x == x0:
                    break
            lens.append(k)
            tot.append(a)
        self.oid, self.pos, self.cum = oid, pos, cum
        self.L = np.array(lens)
        self.Phi = np.array(tot)

    def subspace(self, mu):
        mu = complex(mu)
        okorb = np.abs(self.Phi * mu ** (-self.L.astype(float)) - 1) < 1e-8
        sp = Subspace.__new__(Subspace)
        sp.pi, sp.diag, sp.mu = self.pi, self.diag, mu
        newid = -np.ones(len(self.L), dtype=np.int64)
        newid[okorb] = np.arange(okorb.sum())
        sp.orbit = newid[self.oid]
        sp.mask = sp.orbit >= 0
        sp.oid = sp.orbit[sp.mask]
        sp.dim = int(okorb.sum())
        Lx = self.L[self.oid]
        coef = self.cum * mu ** (-self.pos.astype(float)) / np.sqrt(Lx)
        sp.w = coef[sp.mask]
        return sp

    def spectrum_weights(self, psi, mus):
        """Squared norm of the projection of psi onto each eigenspace mu."""
        out = []
        for mu in mus:
            sp = self.subspace(mu)
            out.append(np.linalg.norm(sp.reduce(psi)) ** 2 if sp.dim else 0.0)
        return np.array(out)


def power_diag(pi, diag, s):
    """T^s = Dsite^{(s)} P_{pi^s}: per-site diagonal phases."""
    inv = np.argsort(pi)
    out = {}
    for k in range(N):
        v = np.ones(4, complex)
        j = k
        for t in range(s):
            if j in diag:
                v = v * np.asarray(diag[j], complex)
            j = inv[j]
        if np.abs(v - 1).max() > 1e-12:
            out[k] = v
    return out


def _canon(a):
    r = np.round(np.mod(a, 2 * np.pi), 6)
    r[r >= round(2 * np.pi, 6) - 1e-6] = 0.0
    return np.sort(r)


def _monomial_spec(sites, perm_sites, dg):
    """Eigenvalue angles of (x)_{i in sites} dg_i  P restricted to sites (perm maps sites->sites)."""
    m = len(sites)
    loc = {s: i for i, s in enumerate(sites)}
    words = np.array(np.unravel_index(np.arange(4 ** m), (4,) * m)).T
    img = np.zeros_like(words)
    for s in sites:
        img[:, loc[perm_sites[s]]] = words[:, loc[s]]
    ph = np.ones(len(words), complex)
    for s in sites:
        if s in dg:
            ph *= dg[s][img[:, loc[s]]]
    target = np.ravel_multi_index(img.T, (4,) * m)
    X = np.zeros((4 ** m, 4 ** m), complex)
    X[target, np.arange(4 ** m)] = ph
    return _canon(np.angle(np.linalg.eigvals(X)))


def lemma11_violations(pi, diag, mu, tol=1e-6):
    """Lemma 1.1 (draft_2) for all powers T^s and all side-preserving 4|4 cuts. Returns list of failures."""
    fails = []
    order = 1
    p = list(pi)
    while p != list(range(N)):
        p = compose(pi, p)
        order += 1
    ps = list(range(N))
    for s in range(1, order):
        ps = compose(pi, ps)
        dg = power_diag(pi, diag, s)
        for S, Sc in PB.cuts:
            if set(ps[j] for j in S) != set(S):
                continue
            a = _monomial_spec(S, ps, dg)
            b = _canon(np.angle(mu ** s) - _monomial_spec(Sc, ps, dg))
            d = np.abs(a - b).max()
            if d > tol:
                fails.append((s, tuple(S), float(d)))
    return fails


def group_closure(gens):
    e = list(range(N))
    G = {tuple(e)}
    frontier = [tuple(e)]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                k = tuple(compose(h, list(g)))
                if k not in G:
                    G.add(k)
                    new.append(k)
        frontier = new
    return [list(g) for g in G]


def cut_orbits(gens):
    """Representatives (index into PB.cuts) and multiplicities of cut orbits."""
    key = {}
    for i, (S, _) in enumerate(PB.cuts):
        key[frozenset(S)] = i
    def canon(S):
        S = frozenset(S)
        return S if 0 in S else frozenset(range(N)) - S
    G = group_closure(gens)
    seen, reps, mult = set(), [], []
    for i, (S, _) in enumerate(PB.cuts):
        if i in seen:
            continue
        orb = {key[canon([g[s] for s in S])] for g in G}
        seen |= orb
        reps.append(i)
        mult.append(len(orb))
    return reps, np.array(mult, float)


class Loss:
    def __init__(self, cut_ids, mult):
        self.cuts = [PB.cuts[i] for i in cut_ids]
        self.mult = mult
        self.D = PB.D

    def err2_grad(self, psi, need_grad=True):
        """psi unit. returns e^2 per cut and Wirtinger-type gradients g (df = Re<g, dpsi>)."""
        x = psi.reshape(SHAPE)
        u = np.empty(len(self.cuts))
        grads = []
        for i, cut in enumerate(self.cuts):
            m = np.ascontiguousarray(PB.flatten(x, cut))
            c = zherk(float(self.D), m, lower=1)
            c = np.tril(c) + np.tril(c, -1).conj().T
            c[np.diag_indices(self.D)] -= 1
            u[i] = np.vdot(c, c).real / self.D
            if need_grad:
                g = 4 * (c @ m)
                grads.append(PB.unflatten(g, cut).ravel())
        return u, (np.array(grads) if need_grad else None)


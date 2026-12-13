"""NUMERICAL exploration: which subsets of cut conditions can vanish simultaneously in V_mu?

Minimises sum_{C in S} f_C(psi), f_C = 256 tr rho_C^2 / ||psi||^4 - 1, over psi in V_mu = ker(T - mu),
T = D_0 D_1 P_pi built from scratch (basis checked against T on every basis vector).
This is evidence only (numerical); it proves nothing about L3.

usage: python cutsubset_opt_claudeopus55_r1.py
"""
import sys, time
from itertools import combinations
import numpy as np
from scipy.optimize import minimize

PI = [4, 3, 6, 7, 2, 1, 0, 5]
SHAPE = (4,) * 8
DS = np.array([1, 1, -1, -1])


def T_map():
    d = np.indices(SHAPE).reshape(8, -1)
    y = np.empty_like(d)
    for j in range(8):
        y[PI[j]] = d[j]
    tgt = np.ravel_multi_index(y, SHAPE)
    sign = DS[y[0]] * DS[y[1]]
    return tgt, sign


def apply_T(psi, tgt, sign):
    out = np.zeros_like(psi)
    out[tgt] = sign * psi
    return out


def basis(mu):
    tgt, sign = T_map()
    seen = np.zeros(65536, bool)
    idx, val, col = [], [], []
    ncol = 0
    for r in range(65536):
        if seen[r]:
            continue
        words, b = [], [1.0 + 0j]
        x = r
        while not seen[x]:
            seen[x] = True
            words.append(x)
            b.append(b[-1] * sign[x] / mu)
            x = tgt[x]
        assert x == r
        if abs(b[-1] - 1) < 1e-9:
            n = len(words)
            for w, bb in zip(words, b[:-1]):
                idx.append(w); val.append(bb / np.sqrt(n)); col.append(ncol)
            ncol += 1
    idx, val, col = map(np.array, (idx, val, col))
    return idx, val, col, ncol, tgt, sign


def cut_perm(C):
    rest = [j for j in range(8) if j not in C]
    return list(C) + rest


CUTS35 = [c for c in combinations(range(8), 4) if 0 in c]


class Obj:
    def __init__(self, mu, cuts):
        self.idx, self.val, self.col, self.n, tgt, sign = basis(mu)
        self.cuts = cuts
        # sanity: T v = mu v on a random combination
        c = np.random.default_rng(0).normal(size=self.n) + 1j * np.random.default_rng(1).normal(size=self.n)
        psi = self.psi(c)
        assert np.linalg.norm(apply_T(psi, tgt, sign) - mu * psi) < 1e-9 * np.linalg.norm(psi)

    def psi(self, c):
        p = np.zeros(65536, complex)
        p[self.idx] = self.val * c[self.col]
        return p

    def errs(self, c, cuts=None):
        p = self.psi(c); p /= np.linalg.norm(p)
        out = []
        for C in (cuts or CUTS35):
            M = p.reshape(SHAPE).transpose(cut_perm(C)).reshape(256, 256)
            r = M @ M.conj().T
            out.append(16 * np.linalg.norm(r - np.eye(256) / 256))
        return np.array(out)

    def fg(self, x):
        c = x[:self.n] + 1j * x[self.n:]
        p = self.psi(c)
        nn = np.vdot(p, p).real
        f = 0.0
        g = np.zeros(65536, complex)
        P4 = p.reshape(SHAPE)
        for C in self.cuts:
            perm = cut_perm(C)
            M = P4.transpose(perm).reshape(256, 256)
            r = M @ M.conj().T
            P = np.vdot(r, r).real
            f += 256 * P / nn**2 - 1
            gM = 256 * (2 * (r @ M) / nn**2)
            g += gM.reshape(SHAPE).transpose(np.argsort(perm)).ravel() - 256 * 2 * P / nn**3 * p
        gc = np.zeros(self.n, complex)
        np.add.at(gc, self.col, np.conj(self.val) * g[self.idx])
        return f, np.concatenate([2 * gc.real, 2 * gc.imag])


def run(mu, cuts, seeds=3, maxiter=3000, label=""):
    ob = Obj(mu, cuts)
    best = None
    for s in range(seeds):
        rng = np.random.default_rng(1000 + s)
        x0 = rng.normal(size=2 * ob.n)
        res = minimize(ob.fg, x0, jac=True, method="L-BFGS-B", options={"maxiter": maxiter, "gtol": 1e-12, "ftol": 1e-15})
        if best is None or res.fun < best.fun:
            best = res
        print(f"  {label} seed {s}: sum f = {res.fun:.3e} ({res.nit} its)", flush=True)
    c = best.x[:ob.n] + 1j * best.x[ob.n:]
    e = ob.errs(c)
    return best.fun, e, c


def name(C):
    return "".join(map(str, C))


if __name__ == "__main__":
    zeta = np.exp(2j * np.pi / 8)
    mus = {"-i": -1j, "1": 1.0 + 0j, "zeta": zeta}
    fixed = [(0, 2, 4, 6), (0, 1, 2, 7), (0, 2, 3, 5)]
    tests = [
        ("coarse: 0246,0127,0235", fixed),
        ("all 35", CUTS35),
        ("all except 0235", [c for c in CUTS35 if c != (0, 2, 3, 5)]),
    ]
    which = sys.argv[1:] or ["-i"]
    for m in which:
        for lab, cuts in tests:
            t0 = time.time()
            f, e, c = run(mus[m], cuts, seeds=2, label=lab)
            emax_sel = max(e[CUTS35.index(C)] for C in cuts)
            print(f"mu={m} [{lab}] best sum f={f:.3e}; max error on selected cuts {emax_sel:.3e}; "
                  f"max over all 35 {e.max():.4f}; time {time.time()-t0:.0f}s", flush=True)

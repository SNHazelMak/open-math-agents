"""Descent inside an LU-twisted symmetric subspace V(pi, D, mu).

Stage 1: annealed smooth-max (log-sum-exp of squared cut errors, cut-orbit multiplicities) with L-BFGS.
Stage 2: damped active-set minimax steps (proximal linearised max, dual QP on the simplex, LM-style damping).
"""
from __future__ import annotations

import json
import math
import time

import numpy as np
from scipy.optimize import minimize

from twist import *


class SubOpt:
    def __init__(self, sp, gens, log=print):
        self.sp = sp
        reps, mult = cut_orbits(gens)
        self.loss = Loss(reps, mult)
        self.mult = mult
        self.log = log
        self.best_e, self.best_c = math.inf, None
        self.nev = 0

    def eval(self, c, grad=True):
        nc = np.linalg.norm(c)
        psi = self.sp.expand(c / nc)
        u, g = self.loss.err2_grad(psi, grad)
        self.nev += 1
        e = math.sqrt(u.max())
        if e < self.best_e:
            self.best_e, self.best_c = e, c / nc
        if not grad:
            return u, None
        G = np.array([self.sp.reduce(gi) for gi in g])
        ch = c / nc
        G = (G - np.outer((G @ ch.conj()).real, ch)) / nc  # tangent; Re<ch, G_i>
        return u, G

    def smooth(self, c, tau, maxiter, deadline):
        m = self.mult / self.mult.sum()
        n = len(c)

        def f(x):
            if time.time() > deadline:
                raise TimeoutError
            cc = x[:n] + 1j * x[n:]
            u, G = self.eval(cc)
            z = (u - u.max()) / tau
            w = m * np.exp(z)
            F = u.max() + tau * math.log(w.sum())
            gc = (w / w.sum()) @ G
            return F, np.concatenate([gc.real, gc.imag])

        x0 = np.concatenate([c.real, c.imag])
        try:
            r = minimize(f, x0, jac=True, method="L-BFGS-B", options={"maxiter": maxiter, "maxcor": 30, "gtol": 1e-12, "ftol": 1e-15})
            x = r.x
        except TimeoutError:
            return self.best_c
        cc = x[:n] + 1j * x[n:]
        return cc / np.linalg.norm(cc)

    def minimax(self, c, iters, deadline, lam=None):
        u, G = self.eval(c)
        for it in range(iters):
            if time.time() > deadline:
                break
            k = len(u)
            Q = (G.conj() @ G.T).real
            if lam is None:
                lam = 10 * np.sqrt(np.trace(Q) / k) / max(u.max(), 1e-12)
            improved = False
            for _ in range(12):
                w = _dual_simplex(u, Q, lam)
                d = -(w @ G) / lam
                cn = c + d
                cn /= np.linalg.norm(cn)
                un, Gn = self.eval(cn)
                pred = (u + (G.conj() @ d).real).max()
                if un.max() < u.max() - 1e-14:
                    c, u, G = cn, un, Gn
                    lam *= 0.5
                    improved = True
                    break
                lam *= 4
            if not improved:
                break
            if it % 20 == 0:
                self.log({"stage": "minimax", "it": it, "max_err": math.sqrt(u.max()), "lam": lam})
        return c, lam


def _dual_simplex(u, Q, lam, iters=500):
    """max_w sum w u - w^T Q w / (2 lam) over the simplex (projected gradient, small k)."""
    k = len(u)
    w = np.zeros(k)
    w[np.argmax(u)] = 1.0
    L = np.linalg.eigvalsh(Q).max() / lam + 1e-12
    for _ in range(iters):
        g = u - Q @ w / lam
        w = _proj_simplex(w + g / L)
    return w


def _proj_simplex(v):
    s = np.sort(v)[::-1]
    cs = np.cumsum(s) - 1
    r = np.nonzero(s - cs / (np.arange(len(v)) + 1) > 0)[0][-1]
    return np.maximum(v - cs[r] / (r + 1), 0)


def run(sp, gens, c0, budget, log=print, taus=(3e-2, 1e-2, 3e-3, 1e-3, 3e-4), per=300):
    opt = SubOpt(sp, gens, log)
    deadline = time.time() + budget
    c = c0 / np.linalg.norm(c0)
    u, _ = opt.eval(c, False)
    log({"stage": "seed", "max_err": math.sqrt(u.max())})
    for tau in taus:
        if time.time() > deadline:
            break
        c = opt.smooth(c, tau, per, deadline)
        u, _ = opt.eval(c, False)
        log({"stage": "smooth", "tau": tau, "max_err": math.sqrt(u.max()), "best": opt.best_e, "nev": opt.nev})
    lam = None
    while time.time() < deadline:
        c2, lam = opt.minimax(c, 200, deadline, lam)
        u, _ = opt.eval(c2, False)
        log({"stage": "minimax_done", "max_err": math.sqrt(u.max()), "best": opt.best_e})
        if np.allclose(c2, c):
            break
        c = c2
    return opt.best_c, opt.best_e

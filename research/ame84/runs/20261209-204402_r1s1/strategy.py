"""Accelerated averaged projections + Douglas-Rachford kicks over the cut constraints.

For a unit state psi, dist(psi, A_i)^2 = 2 - 2 ||M_i||_* / sqrt(D) where A_i is the set of states
whose cut-i flattening is a scaled isometry. Averaged projections is exactly gradient descent on
F(psi) = sum_i dist(psi, A_i)^2 (gradient = sum_i (psi - P_i psi)); ap_polar's cyclic variant stalls
at its critical points. Here we (1) minimise F on the sphere with L-BFGS (accelerated averaged
projections), (2) when L-BFGS stalls, run a divide-and-concur RRR (Douglas-Rachford on the product
space of the cut sets) burst started from the stalled point to leave the basin, then repeat;
(3) polish any near-solution with cyclic projections. Polar factors use threaded single-BLAS eigh.
"""
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np
from scipy.optimize import minimize

try:
    from threadpoolctl import threadpool_limits
except ImportError:  # pragma: no cover
    threadpool_limits = None

NAME = "r1s1"
PARENT = "ap_polar"
IDEA = "L-BFGS on sum of squared distances to cut sets (=accelerated averaged projections) with divide-and-concur RRR kicks to escape stalls, cyclic polish."

_EX = ThreadPoolExecutor(4)


class _Done(Exception):
    pass


def _polar(M):
    H = M @ M.conj().T
    w, V = np.linalg.eigh(H)
    w = np.maximum(w, 1e-300)
    s = np.sqrt(w)
    return (V * (1.0 / s)) @ (V.conj().T @ M), float(s.sum())


def _polars(problem, Y):
    """Y: (m, *shape) or a single state; returns (stack of P_i(Y_i) * sqrt(D), nuclear norms)."""
    single = Y.ndim == problem.n

    def one(i):
        c = problem.cuts[i]
        Q, nuc = _polar(problem.flatten(Y if single else Y[i], c))
        return problem.unflatten(Q, c), nuc
    out = list(_EX.map(one, range(len(problem.cuts))))
    return np.stack([o[0] for o in out]), np.array([o[1] for o in out])


def _polish(problem, psi, t_end, sweeps=300):
    sD = np.sqrt(problem.D)
    for _ in range(sweeps):
        if time.time() > t_end:
            break
        for c in problem.cuts:
            psi = problem.unflatten(_polar(problem.flatten(psi, c))[0] / sD, c)
        if problem.metrics(psi)["max_err"] < 1e-13:
            break
    return psi


def _search(problem, rng, budget_s, log):
    t_end = time.time() + budget_s
    m, N, sD = len(problem.cuts), problem.d ** problem.n, np.sqrt(problem.D)
    best = {"psi": None, "err": float("inf")}
    state = {"last_log": 0.0, "phase": 0, "round": 0}

    def record(psi, extra):
        met = problem.metrics(psi)
        log({**met, **extra, "phase": state["phase"], "round": state["round"]})
        if met["max_err"] < best["err"]:
            best["psi"], best["err"] = psi.copy(), met["max_err"]
        return met["max_err"]

    def fg(x):
        if time.time() > t_end:
            raise _Done
        v = x[:N] + 1j * x[N:]
        r = np.linalg.norm(v)
        phi = (v / r).reshape(problem.shape)
        Q, nuc = _polars(problem, phi)
        f = float(np.sum(2.0 - 2.0 * nuc / sD))
        g = -2.0 / sD * Q.sum(axis=0).ravel()
        p = phi.ravel()
        g = (g - np.vdot(p, g).real * p) / r
        if time.time() - state["last_log"] > 1.0:
            state["last_log"] = time.time()
            e = record(phi, {"F": f})
            if e < 1e-6:
                raise _Done
        return f, np.concatenate([g.real, g.imag])

    def lbfgs(psi):
        x0 = np.concatenate([psi.ravel().real, psi.ravel().imag])
        state["phase"] = 1
        last = {"x": x0}

        def cb(xk):
            last["x"] = xk
        try:
            res = minimize(fg, x0, jac=True, method="L-BFGS-B", callback=cb,
                           options={"maxiter": 3000, "maxcor": 30, "ftol": 1e-15, "gtol": 1e-12})
            x = res.x
        except _Done:
            x = last["x"]
        v = x[:N] + 1j * x[N:]
        return (v / np.linalg.norm(v)).reshape(problem.shape)

    def rrr(psi, iters, beta):
        state["phase"] = 2
        X = np.stack([psi] * m) + 0.3 * np.stack([problem.random_state(rng) for _ in range(m)])
        z = X.mean(axis=0)
        for it in range(iters):
            if time.time() > t_end:
                break
            z = X.mean(axis=0)
            PA = _polars(problem, 2 * z[None] - X)[0] / sD
            X += beta * (PA - z[None])
        z = X.mean(axis=0)
        return z / np.linalg.norm(z)

    while time.time() < t_end:
        psi = problem.random_state(rng)
        prev = float("inf")
        for kick in range(6):
            state["round"] += 1
            psi = lbfgs(psi)
            e = record(psi, {"kick": kick})
            if e < 1e-3:
                pol = _polish(problem, psi, t_end)
                if record(pol, {"polish": 1}) < 1e-12:
                    return best["psi"]
            if e > 0.98 * prev and kick >= 2:
                break  # kicks are not helping: fresh restart
            prev = min(prev, e)
            psi = rrr(psi, iters=60, beta=0.5)
    return best["psi"]


def search(problem, rng, budget_s, log):
    if threadpool_limits is None:
        return _search(problem, rng, budget_s, log)
    with threadpool_limits(1):
        return _search(problem, rng, budget_s, log)

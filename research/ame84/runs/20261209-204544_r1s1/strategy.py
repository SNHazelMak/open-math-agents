"""Accelerated averaged projections (+ phase-retrieval-style modulus set) + Douglas-Rachford kicks.

For a unit state psi, dist(psi, A_i)^2 = 2 - 2 ||M_i||_* / sqrt(D) where A_i is the set of states
whose cut-i flattening is a scaled isometry. Averaged projections is gradient descent on
F(psi) = sum_i dist(psi, A_i)^2 (gradient = sum_i (psi - P_i psi)); ap_polar's cyclic variant stalls
at its critical points. Restarts alternate between
  * "phase" mode: psi restricted to the constant-modulus set (|psi_x| = N^-1/2, as for graph states,
    but arbitrary phases => non-stabilizer states allowed); minimise F over phases with L-BFGS,
    then release the constraint and continue in free mode;
  * "free" mode: L-BFGS on F over the sphere, with divide-and-concur RRR bursts (Douglas-Rachford on
    the product space of cut sets) used as kicks when L-BFGS stalls.
Near-solutions are polished with cyclic projections. Polar factors use threaded single-BLAS eigh.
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
IDEA = "L-BFGS on sum of squared distances to cut sets (=accelerated averaged projections), alternating constant-modulus (phase-state) and free restarts, RRR kicks, cyclic polish."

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
    state = {"last_log": 0.0, "phase": "", "round": 0}

    def record(psi, extra):
        met = problem.metrics(psi)
        log({**met, **extra, "phase": state["phase"], "round": state["round"]})
        if met["max_err"] < best["err"]:
            best["psi"], best["err"] = psi.copy(), met["max_err"]
        return met["max_err"]

    def F_and_grad(phi):
        Q, nuc = _polars(problem, phi)
        f = float(np.sum(2.0 - 2.0 * nuc / sD))
        return f, (-2.0 / sD * Q.sum(axis=0)).ravel()

    def maybe_log(phi, f):
        if time.time() - state["last_log"] > 1.0:
            state["last_log"] = time.time()
            if record(phi, {"F": f}) < 1e-6:
                raise _Done

    def fg_free(x):
        if time.time() > t_end:
            raise _Done
        v = x[:N] + 1j * x[N:]
        r = np.linalg.norm(v)
        p = v / r
        phi = p.reshape(problem.shape)
        f, g = F_and_grad(phi)
        g = (g - np.vdot(p, g).real * p) / r
        maybe_log(phi, f)
        return f, np.concatenate([g.real, g.imag])

    def fg_phase(th):
        if time.time() > t_end:
            raise _Done
        p = np.exp(1j * th) / np.sqrt(N)
        phi = p.reshape(problem.shape)
        f, g = F_and_grad(phi)
        maybe_log(phi, f)
        return f, -np.imag(np.conj(g) * p)

    def run_lbfgs(fg, x0, maxiter=3000):
        last = {"x": x0}

        def cb(xk):
            last["x"] = xk
        try:
            res = minimize(fg, x0, jac=True, method="L-BFGS-B", callback=cb,
                           options={"maxiter": maxiter, "maxcor": 30, "ftol": 1e-15, "gtol": 1e-12})
            return res.x
        except _Done:
            return last["x"]

    def lbfgs_free(psi):
        state["phase"] = "free"
        x = run_lbfgs(fg_free, np.concatenate([psi.ravel().real, psi.ravel().imag]))
        v = x[:N] + 1j * x[N:]
        return (v / np.linalg.norm(v)).reshape(problem.shape)

    def lbfgs_phase(th):
        state["phase"] = "phase"
        th = run_lbfgs(fg_phase, th)
        return (np.exp(1j * th) / np.sqrt(N)).reshape(problem.shape)

    def rrr(psi, iters, beta):
        state["phase"] = "rrr"
        X = np.stack([psi] * m) + 0.3 * np.stack([problem.random_state(rng) for _ in range(m)])
        for _ in range(iters):
            if time.time() > t_end:
                break
            z = X.mean(axis=0)
            PA = _polars(problem, 2 * z[None] - X)[0] / sD
            X += beta * (PA - z[None])
        z = X.mean(axis=0)
        return z / np.linalg.norm(z)

    def finish(psi):
        e = record(psi, {})
        if e < 1e-3:
            pol = _polish(problem, psi, t_end)
            if record(pol, {"polish": 1}) < 1e-12:
                return True
        return False

    restart = 0
    while time.time() < t_end:
        restart += 1
        state["round"] += 1
        if restart % 2 == 1:
            psi = lbfgs_phase(rng.uniform(0, 2 * np.pi, N))
            if finish(psi):
                return best["psi"]
            psi = lbfgs_free(psi)
            if finish(psi):
                return best["psi"]
            continue
        psi, prev = problem.random_state(rng), float("inf")
        for kick in range(4):
            psi = lbfgs_free(psi)
            if finish(psi):
                return best["psi"]
            e = best["err"]
            if e > 0.98 * prev and kick >= 1:
                break
            prev = min(prev, e)
            psi = rrr(psi, iters=60, beta=0.5)
            state["round"] += 1
    return best["psi"]


def search(problem, rng, budget_s, log):
    if threadpool_limits is None:
        return _search(problem, rng, budget_s, log)
    with threadpool_limits(1):
        return _search(problem, rng, budget_s, log)

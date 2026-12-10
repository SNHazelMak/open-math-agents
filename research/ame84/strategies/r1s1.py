"""Relaxed (band) projections with continuation + accelerated averaged projections + DR kicks.

For a unit state psi, dist(psi, A_i)^2 = ||s_i - D^-1/2||^2 (s_i = singular values of the cut-i
flattening), and averaged projections is gradient descent on F = sum_i dist(psi, A_i)^2.
ap_polar's cyclic projections stall at critical points of F. Here:
  * Relaxed sets A_i(eps) = {s_ij in [(1-eps), (1+eps)] D^-1/2}: fat for large eps, exact at eps=0.
    We minimise F_eps = sum_i dist(psi, A_i(eps))^2 with L-BFGS on the sphere for a decreasing eps
    schedule (continuation), so the iterate tracks the shrinking intersection instead of being
    captured by a local minimum of the exact F.
  * Restarts alternate free states with the cyclic-party-symmetric subspace (a generic convex set
    compatible with the family of cuts; it shrinks the search space by ~n).
  * At eps=0 a stall triggers a divide-and-concur RRR burst (Douglas-Rachford on the product
    space of cut sets) as a kick; near-solutions are polished with cyclic projections.
Polar/SVD data come from threaded single-BLAS eigh of M M^dagger.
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
IDEA = "L-BFGS (accelerated averaged projections) with continuation either in the constraint set (add cuts one by one) or in relaxed singular-value bands eps->0, RRR kicks, cyclic polish."

_EX = ThreadPoolExecutor(4)


class _Done(Exception):
    pass


def _eig(M):
    w, V = np.linalg.eigh(M @ M.conj().T)
    return np.sqrt(np.maximum(w, 1e-300)), V


def _search(problem, rng, budget_s, log):
    t_end = time.time() + budget_s
    n, m, N, sD = problem.n, len(problem.cuts), problem.d ** problem.n, np.sqrt(problem.D)
    best = {"psi": None, "err": float("inf")}
    st = {"last_log": 0.0, "mode": "", "eps": 0.0, "round": 0, "sym": False, "w": np.ones(m)}

    def record(psi, extra):
        met = problem.metrics(psi)
        log({**met, **extra, "mode": st["mode"], "eps": st["eps"], "round": st["round"]})
        if met["max_err"] < best["err"]:
            best["psi"], best["err"] = psi.copy(), met["max_err"]
        return met["max_err"]

    def symmetrize(a):
        if not st["sym"]:
            return a
        out = a.copy()
        for k in range(1, n):
            out += np.moveaxis(a, list(range(n)), [(j + k) % n for j in range(n)])
        return out / n

    def F_grad(phi, eps):
        lo, hi = (1 - eps) / sD, (1 + eps) / sD

        def one(i):
            c = problem.cuts[i]
            M = problem.flatten(phi, c)
            s, V = _eig(M)
            r = np.where(s > hi, s - hi, np.where(s < lo, s - lo, 0.0))
            w = st["w"][i]
            G = (V * (2 * w * r / s)) @ (V.conj().T @ M)
            return w * float(r @ r), problem.unflatten(G, c)
        out = list(_EX.map(one, [i for i in range(m) if st["w"][i] > 0]))
        return sum(o[0] for o in out), sum(o[1] for o in out)

    def fg(x):
        if time.time() > t_end:
            raise _Done
        v = x[:N] + 1j * x[N:]
        r = np.linalg.norm(v)
        p = v / r
        phi = p.reshape(problem.shape)
        f, G = F_grad(phi, st["eps"])
        g = symmetrize(G).ravel()
        g = (g - np.vdot(p, g).real * p) / r
        if time.time() - st["last_log"] > 1.0:
            st["last_log"] = time.time()
            if record(phi, {"F": f}) < 1e-6:
                raise _Done
        return f, np.concatenate([g.real, g.imag])

    def lbfgs(psi, maxiter):
        x0 = np.concatenate([psi.ravel().real, psi.ravel().imag])
        last = {"x": x0}

        def cb(xk):
            last["x"] = xk
        try:
            x = minimize(fg, x0, jac=True, method="L-BFGS-B", callback=cb,
                         options={"maxiter": maxiter, "maxcor": 30, "ftol": 1e-15, "gtol": 1e-12}).x
        except _Done:
            x = last["x"]
        v = x[:N] + 1j * x[N:]
        return (v / np.linalg.norm(v)).reshape(problem.shape)

    def polar_proj(Y, c):
        M = problem.flatten(Y, c)
        s, V = _eig(M)
        return problem.unflatten((V * (1.0 / s)) @ (V.conj().T @ M) / sD, c)

    def rrr(psi, iters, beta=0.5):
        st["mode"] = "rrr"
        X = np.stack([psi] * m) + 0.3 * np.stack([problem.random_state(rng) for _ in range(m)])
        for _ in range(iters):
            if time.time() > t_end:
                break
            z = X.mean(axis=0)
            Y = 2 * z[None] - X
            PA = np.stack(list(_EX.map(lambda i: polar_proj(Y[i], problem.cuts[i]), range(m))))
            X += beta * (PA - z[None])
        z = X.mean(axis=0)
        return z / np.linalg.norm(z)

    def finish(psi):
        if record(psi, {}) < 1e-3:
            for _ in range(300):
                if time.time() > t_end:
                    break
                for c in problem.cuts:
                    psi = polar_proj(psi, c)
                if problem.metrics(psi)["max_err"] < 1e-13:
                    break
            return record(psi, {"polish": 1}) < 1e-12
        return False

    eps_sched = [0.5, 0.3, 0.15, 0.07, 0.03, 0.0]
    restart = 0
    while time.time() < t_end:
        restart += 1
        st["round"] = restart
        psi = problem.random_state(rng)
        if restart % 2 == 1:
            # continuation in the constraint set: add cuts one at a time (random order)
            st["mode"], st["eps"] = "addcut", 0.0
            order = rng.permutation(m)
            for k in range(2, m + 1):
                st["w"] = np.zeros(m)
                st["w"][order[:k]] = 1.0
                psi = lbfgs(psi, 300 if k < m else 3000)
                record(psi, {"stage_end": 1, "k": k})
        else:
            st["mode"] = "cont"
            st["w"] = np.ones(m)
            for eps in eps_sched:
                st["eps"] = eps
                psi = lbfgs(psi, 300 if eps > 0 else 3000)
                record(psi, {"stage_end": 1})
        st["eps"], st["w"] = 0.0, np.ones(m)
        if finish(psi):
            return best["psi"]
        prev = best["err"]
        for kick in range(2):
            psi = rrr(psi, 60)
            st["mode"] = "free"
            psi = lbfgs(psi, 3000)
            if finish(psi):
                return best["psi"]
            if best["err"] > 0.98 * prev:
                break
            prev = best["err"]
    return best["psi"]


def search(problem, rng, budget_s, log):
    if threadpool_limits is None:
        return _search(problem, rng, budget_s, log)
    with threadpool_limits(1):
        return _search(problem, rng, budget_s, log)

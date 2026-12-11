"""Product-space RRR / RAAR ("divide and concur") over the cut constraints.

Each cut i keeps its own replica X_i of the state. Concur: z = mean_i X_i (diagonal projection).
Divide: P_i = polar projection of cut i (all cuts projected in parallel; threaded single-BLAS
eigh-polar is ~10x faster than the core's SVD on this machine). Updates per restart cycle:
  RRR : X_i += beta * (P_i(2z - X_i) - z)
  RAAR: X_i  = beta * (X_i + P_i(2z - X_i) - z) + (1 - beta) * P_i(X_i)
Restarts on gap stagnation; any good concur point is polished by cyclic projections.
"""
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np

try:
    from threadpoolctl import threadpool_limits
except ImportError:  # pragma: no cover
    threadpool_limits = None

NAME = "r1s1"
PARENT = "ap_polar"
IDEA = "Divide-and-concur RRR/RAAR on product space of cut sets, threaded eigh-polar, beta/mode cycling, gap-stall restarts, cyclic polish."

_EX = ThreadPoolExecutor(4)


def _polar(M, D):
    H = M @ M.conj().T
    w, V = np.linalg.eigh(H)
    w = np.maximum(w, 1e-300)
    return (V * (w ** -0.5)) @ (V.conj().T @ M) / np.sqrt(D)


def _proj_all(problem, Y):
    """Y: (m, *shape); returns stack of P_i(Y_i)."""
    def one(i):
        c = problem.cuts[i]
        return problem.unflatten(_polar(problem.flatten(Y[i], c), problem.D), c)
    return np.stack(list(_EX.map(one, range(len(problem.cuts)))))


def _polish(problem, psi, t_end, sweeps=300):
    for _ in range(sweeps):
        if time.time() > t_end:
            break
        for c in problem.cuts:
            psi = problem.unflatten(_polar(problem.flatten(psi, c), problem.D), c)
        if problem.metrics(psi)["max_err"] < 1e-13:
            break
    return psi


def _search(problem, rng, budget_s, log):
    t_end = time.time() + budget_s
    m = len(problem.cuts)
    best, best_err = None, float("inf")
    schedule = [("rrr", 0.5), ("raar", 0.85), ("rrr", 0.2), ("raar", 0.7), ("rrr", 0.8)]
    restart = 0
    while time.time() < t_end:
        mode, beta = schedule[restart % len(schedule)]
        restart += 1
        psi0 = problem.random_state(rng)
        X = np.stack([psi0] * m) + 0.05 * np.stack([problem.random_state(rng) for _ in range(m)])
        it, best_gap_run, last_improve = 0, float("inf"), 0
        while time.time() < t_end:
            z = X.mean(axis=0)
            PA = _proj_all(problem, 2 * z[None] - X)
            diff = PA - z[None]
            gap = float(np.sqrt(np.vdot(diff, diff).real / m))
            if mode == "rrr":
                X += beta * diff
            else:
                PX = _proj_all(problem, X)
                X = beta * (X + diff) + (1 - beta) * PX
            it += 1
            if gap < 0.995 * best_gap_run:
                best_gap_run, last_improve = gap, it
            if it % 10 == 0 or gap < 1e-5:
                nz = np.linalg.norm(z)
                cand = z / nz if nz > 1e-12 else problem.random_state(rng)
                met = problem.metrics(cand)
                log({**met, "gap": gap, "znorm": float(nz), "iter": it, "restart": restart,
                     "mode": mode, "beta": beta})
                if met["max_err"] < best_err:
                    best, best_err = cand.copy(), met["max_err"]
                if met["max_err"] < 0.05 or gap < 1e-5:
                    pol = _polish(problem, cand, t_end)
                    pm = problem.metrics(pol)
                    log({**pm, "gap": gap, "iter": it, "restart": restart, "polish": 1})
                    if pm["max_err"] < best_err:
                        best, best_err = pol.copy(), pm["max_err"]
                    if pm["max_err"] < 1e-12:
                        return best
            if it - last_improve > max(400, 60 * m):
                break  # stalled: restart with next (mode, beta)
    return best


def search(problem, rng, budget_s, log):
    if threadpool_limits is None:
        return _search(problem, rng, budget_s, log)
    with threadpool_limits(1):
        return _search(problem, rng, budget_s, log)

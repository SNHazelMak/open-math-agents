"""Product-space RRR / Douglas-Rachford ("divide and concur") over the cut constraints.

Each cut i keeps its own replica X_i of the state. Concur: z = mean_i X_i (diagonal projection).
Divide: P_i = polar projection of cut i. RRR update X_i += beta * (P_i(2z - X_i) - z).
Unlike cyclic projections this does not get trapped at fixed points of the composed map; it
wanders until it finds a point where all replicas agree. Final polish by cyclic projections.
"""
import time

import numpy as np

NAME = "r1s1"
PARENT = "ap_polar"
IDEA = "Divide-and-concur RRR (Douglas-Rachford on product space of cut sets) with beta schedule, gap-based restarts, cyclic polish."


def _polish(problem, psi, t_end, sweeps=200):
    for _ in range(sweeps):
        if time.time() > t_end:
            break
        for c in problem.cuts:
            psi = problem.project_cut(psi, c)
        if problem.metrics(psi)["max_err"] < 1e-13:
            break
    return psi


def search(problem, rng, budget_s, log):
    t_end = time.time() + budget_s
    m = len(problem.cuts)
    best, best_err = None, float("inf")
    betas = [0.5, 0.3, 0.7, 0.9]
    restart = 0
    while time.time() < t_end:
        beta = betas[restart % len(betas)]
        restart += 1
        psi0 = problem.random_state(rng)
        X = np.stack([psi0 + 0.1 * problem.random_state(rng) for _ in range(m)])
        it, best_gap_run, last_improve = 0, float("inf"), 0
        while time.time() < t_end:
            z = X.mean(axis=0)
            gap2 = 0.0
            for i, c in enumerate(problem.cuts):
                p = problem.project_cut(2 * z - X[i], c)
                diff = p - z
                gap2 += np.vdot(diff, diff).real
                X[i] += beta * diff
            it += 1
            gap = np.sqrt(gap2 / m)
            if gap < 0.999 * best_gap_run:
                best_gap_run, last_improve = gap, it
            if it % 10 == 0 or gap < 1e-6:
                nz = np.linalg.norm(z)
                cand = z / nz if nz > 0 else problem.random_state(rng)
                met = problem.metrics(cand)
                log({**met, "gap": float(gap), "iter": it, "restart": restart, "beta": beta})
                if met["max_err"] < best_err:
                    best, best_err = cand.copy(), met["max_err"]
                if met["max_err"] < 1e-3 or gap < 1e-6:
                    pol = _polish(problem, cand, t_end)
                    pm = problem.metrics(pol)
                    log({**pm, "gap": float(gap), "iter": it, "restart": restart, "polish": 1})
                    if pm["max_err"] < best_err:
                        best, best_err = pol.copy(), pm["max_err"]
                    if pm["max_err"] < 1e-12:
                        return best
            if it - last_improve > max(300, 40 * m):
                break  # no gap progress for a long time: restart with new beta
    return best

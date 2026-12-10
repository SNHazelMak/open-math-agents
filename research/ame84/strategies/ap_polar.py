"""Baseline: cyclic alternating projections onto each cut's scaled-isometry set (polar step)."""
import time

NAME = "ap_polar"
PARENT = None
IDEA = "Cyclic projections: for each cut replace the flattening by its polar factor; random restarts on stall."


def search(problem, rng, budget_s, log):
    t_end = time.time() + budget_s
    best, best_err = None, float("inf")
    while time.time() < t_end:
        psi = problem.random_state(rng)
        prev, sweep = float("inf"), 0
        while time.time() < t_end:
            for cut in rng.permutation(len(problem.cuts)):
                psi = problem.project_cut(psi, problem.cuts[cut])
            sweep += 1
            m = problem.metrics(psi)
            if sweep % 5 == 0 or m["max_err"] < 1e-9:
                log({**m, "sweep": sweep})
            if m["max_err"] < best_err:
                best, best_err = psi.copy(), m["max_err"]
            if m["max_err"] < 1e-12:
                return best
            if sweep % 50 == 0:
                if m["max_err"] > 0.999 * prev:
                    break  # stalled: restart
                prev = m["max_err"]
    return best

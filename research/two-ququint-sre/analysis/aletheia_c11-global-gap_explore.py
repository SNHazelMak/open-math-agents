"""EXPLORATORY (floating point, not a certificate).

Relative-port Gram matrix B(d,e) = sum_s psi(s+d)psi(s-d) conj(psi(s+e)psi(s-e)) on the 13-dim even space.
Checks: P = tr(B_even^2); spectrum at the Alltop state; numerical max of lambda_min(B_even) and min of
lambda_max(B_even) over psi (do they respect the Alltop values 1/25 and 2/25?).

  py -m analysis.aletheia_c11-global-gap_explore      (module name has a hyphen, so run as a script:)
  py analysis\\aletheia_c11-global-gap_explore.py
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import numpy as np
from scipy.optimize import minimize
from engine.core import purity, alltop_f25, normalize, random_state

D = 5
pts = [(a, b) for a in range(D) for b in range(D)]
idx = lambda a, b: (a % D) * D + (b % D)
# even basis: d=0 and one rep of each pair {d,-d}
reps = [(0, 0)]
seen = {(0, 0)}
for d in pts:
    if d not in seen:
        reps.append(d); seen.add(d); seen.add(((-d[0]) % D, (-d[1]) % D))
assert len(reps) == 13


def Xi_even(psi):
    """25 x 13 matrix: column 0 = psi(s)^2, column d = sqrt2 psi(s+d)psi(s-d)."""
    M = np.zeros((25, 13), complex)
    for j, d in enumerate(reps):
        for s in pts:
            M[idx(*s), j] = psi[idx(s[0] + d[0], s[1] + d[1])] * psi[idx(s[0] - d[0], s[1] - d[1])]
        if j > 0:
            M[:, j] *= np.sqrt(2)
    return M


def spec(psi):
    M = Xi_even(normalize(psi))
    return np.linalg.eigvalsh(M.conj().T @ M)


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    for _ in range(3):
        psi = random_state(rng)
        ev = spec(psi)
        print("random: trace", ev.sum().round(12), " sum ev^2 =", (ev ** 2).sum(), " P =", purity(psi))
    ev = spec(alltop_f25())
    print("Alltop spectrum*25:", np.round(ev * 25, 10))

    def neg_lmin(x):
        psi = x[:25] + 1j * x[25:]
        return -spec(psi)[0]

    def lmax(x):
        psi = x[:25] + 1j * x[25:]
        return spec(psi)[-1]

    best_lmin, best_lmax = 0, 1
    for trial in range(20):
        x0 = rng.normal(size=50)
        r = minimize(neg_lmin, x0, method="L-BFGS-B", options={"maxiter": 3000})
        best_lmin = max(best_lmin, -r.fun)
        r2 = minimize(lmax, x0, method="L-BFGS-B", options={"maxiter": 3000})
        best_lmax = min(best_lmax, r2.fun)
        if trial % 5 == 4:
            print(trial, "max lambda_min ~", best_lmin, "(1/25 =", 1 / 25, ", 1/13 =", 1 / 13, ")",
                  " min lambda_max ~", best_lmax, "(2/25 =", 2 / 25, ")", flush=True)


"""Team analytic r6: which unions Z of Lagrangians can carry the exact SIC profile |c|^2 = 1/26?
min_psi V_Z (V_Z = sum_{z in Z\\0} (|c(z)|^2 - 1/26)^2), multistart L-BFGS. Floating point only."""
import numpy as np, sys
from scipy.optimize import minimize
from engine.core import random_state, to_x
from analysis.team_analytic_r6_localsic import vg

lines2 = [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)]  # directions in (u2, v2)
def mask_through_l(dirs):
    M = np.zeros((25, 25))
    for (a, b) in dirs:
        for s in range(5):
            u2, v2 = (s * a) % 5, (s * b) % 5
            for v1 in range(5):
                M[0 * 5 + u2, v1 * 5 + v2] = 1
    M[0, 0] = 0
    return M
def mask_two_transversal():
    M = np.zeros((25, 25)); M[0, :] = 1; M[:, 0] = 1; M[0, 0] = 0; return M   # {u=0} and {v=0}

def run(M, starts, seed=0):
    rng = np.random.default_rng(seed); best = 9
    for k in range(starts):
        r = minimize(lambda x: vg(x, M), to_x(random_state(rng)), jac=True, method="L-BFGS-B",
                     options={"maxiter": 5000, "gtol": 1e-14, "ftol": 1e-20})
        best = min(best, r.fun)
    return best

if __name__ == "__main__":
    print("two transversal Lagrangians (48 pts): min V =", run(mask_two_transversal(), 40))
    for k in range(1, 7):
        M = mask_through_l(lines2[:k])
        print(f"{k} Lagrangians through l ({int(M.sum())} pts): min V =", run(M, 40))

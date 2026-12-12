"""Team analytic r6: more multistarts for min_psi V_{l-perp} (124 labels) and V_{5 Lagrangians through l}
(104 labels); 4 processes. Also prints the structure (r, purity data) at the best l-perp point. Floating point only."""
import numpy as np
from multiprocessing import Pool
from scipy.optimize import minimize
from engine.core import random_state, to_x, to_psi, char
from analysis.team_analytic_r6_localsic import vg
from analysis.team_analytic_r6_perpline import MASK
from analysis.team_analytic_r6_zfeas import mask_through_l, lines2

M5 = mask_through_l(lines2[:5])
def job(args):
    seed, which = args
    M = MASK if which == 6 else M5
    rng = np.random.default_rng(1000 + seed); out = []
    for k in range(75):
        r = minimize(lambda x: vg(x, M), to_x(random_state(rng)), jac=True, method="L-BFGS-B",
                     options={"maxiter": 8000, "gtol": 1e-14, "ftol": 1e-20})
        out.append((r.fun, r.x))
    return out

if __name__ == "__main__":
    with Pool(4) as p:
        for which in (6, 5):
            res = sum(p.map(job, [(s + 10 * which, which) for s in range(4)]), [])
            res.sort(key=lambda t: t[0])
            print(f"{which} Lagrangians through l: 300 starts, 10 smallest V:", np.array([t[0] for t in res[:10]]))
            if which == 6:
                psi = to_psi(res[0][1]); np.save("analysis/team_analytic_r6_lperp_best.npy", psi)
                A = psi.reshape(5, 5); r = (np.abs(A) ** 2).sum(1)
                print("  r_k =", np.round(np.sort(r), 6), " sum r^2 =", (r ** 2).sum(), "(3/13 =", 3 / 13, ")")
                c = char(psi); a2 = np.abs(c) ** 2
                print("  |c|^2 on l-perp\\0: min", (a2 + (1 - MASK) * 9).min(), " max", (a2 * MASK).max())

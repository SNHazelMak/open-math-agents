"""NUMERICAL: optimiser calibration on pairs of pi-fixed cuts in V_{-i} (evidence only)."""
import time
import numpy as np
from scipy.optimize import minimize
from cutsubset_opt_claudeopus55_r1 import Obj

SETS = {"0246+0127": [(0, 2, 4, 6), (0, 1, 2, 7)],
        "0246+0235": [(0, 2, 4, 6), (0, 2, 3, 5)],
        "0127+0235": [(0, 1, 2, 7), (0, 2, 3, 5)],
        "0246+0123": [(0, 2, 4, 6), (0, 1, 2, 3)]}

if __name__ == "__main__":
    for lab, cuts in SETS.items():
        ob = Obj(-1j, cuts)
        t0 = time.time()
        x0 = np.random.default_rng(42).normal(size=2 * ob.n)
        res = minimize(ob.fg, x0, jac=True, method="L-BFGS-B",
                       options={"maxiter": 6000, "gtol": 1e-13, "ftol": 1e-16, "maxcor": 30})
        c = res.x[:ob.n] + 1j * res.x[ob.n:]
        print(f"mu=-i [{lab}] sum f = {res.fun:.3e}, errors {np.round(ob.errs(c, cuts), 6)}, its {res.nit}, {time.time()-t0:.0f}s", flush=True)

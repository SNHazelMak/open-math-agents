"""NUMERICAL: minimise f_0246 + f_0127 + f_0235 (the three pi-fixed cuts) on V_mu for several mu.

Evidence only.  Uses the objective/basis from cutsubset_opt_claudeopus55_r1.py.
"""
import sys, time
import numpy as np
from scipy.optimize import minimize
from cutsubset_opt_claudeopus55_r1 import Obj, CUTS35

zeta = np.exp(2j * np.pi / 8)
MUS = {"-i": -1j, "i": 1j, "1": 1 + 0j, "-1": -1 + 0j, "zeta": zeta, "zeta^3": zeta**3}
FIXED = [(0, 2, 4, 6), (0, 1, 2, 7), (0, 2, 3, 5)]

if __name__ == "__main__":
    which = sys.argv[1].split(",") if len(sys.argv) > 1 else list(MUS)
    seeds = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    for m in which:
        ob = Obj(MUS[m], FIXED)
        vals = []
        t0 = time.time()
        for s in range(seeds):
            x0 = np.random.default_rng(7000 + s).normal(size=2 * ob.n)
            res = minimize(ob.fg, x0, jac=True, method="L-BFGS-B",
                           options={"maxiter": 6000, "gtol": 1e-13, "ftol": 1e-16, "maxcor": 30})
            c = res.x[:ob.n] + 1j * res.x[ob.n:]
            e = ob.errs(c, FIXED)
            vals.append(res.fun)
            print(f"mu={m} seed {s}: sum f = {res.fun:.6e}  errors(0246,0127,0235) = {np.round(e, 6)}  its={res.nit}", flush=True)
        print(f"mu={m}: min sum f over {seeds} seeds = {min(vals):.6e}  ({time.time()-t0:.0f}s)", flush=True)

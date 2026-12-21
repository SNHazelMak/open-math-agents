"""NUMERICAL: the I0 / control endpoints of witness_screen are genuine stationary points.

Replays the 0134+0145 start (eps 0.05, seed 0) for I0 and the control E+0134+0136 with one
L-BFGS chart and prints the termination message and the Riemannian gradient norm.
"""
import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize

from c3_common_claudeopus55_r1 import CONTROLS, I0, CayleyProblem, skew
from pathlib import Path

W0 = list(np.load(Path(__file__).resolve().parent / "witnesses_claudeopus55_r1.npz")["0134+0145"])
rng = np.random.default_rng(20_000)
Wp = [w @ expm(0.05 * skew(rng.normal(size=(32, 32)) + 1j * rng.normal(size=(32, 32))) / np.sqrt(64)) for w in W0]
for nm, cuts in (("I0", I0), ("E+0134+0136", CONTROLS["E+0134+0136"])):
    p = CayleyProblem(cuts, Wp)
    f0, g0 = p.fg(np.zeros(16384))
    res = minimize(p.fg, np.zeros(16384), jac=True, method="L-BFGS-B",
                   options={"maxiter": 300, "maxcor": 30, "gtol": 1e-14, "ftol": 1e-16})
    Ws, _ = p.blocks(res.x)
    p2 = CayleyProblem(cuts, Ws)
    f1, g1 = p2.fg(np.zeros(16384))
    print(f"{nm}: F start {f0:.6f} |grad| {np.linalg.norm(g0):.3e} -> F {f1:.10f}, |grad| at endpoint "
          f"(fresh chart) {np.linalg.norm(g1):.3e}; {res.nit} its; {res.message}")

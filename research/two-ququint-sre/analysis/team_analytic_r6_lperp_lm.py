"""Team analytic r6: Levenberg-Marquardt + basin hopping for the l-perp local SIC system
|c(z)|^2 = 1/26 on the 124 nonzero labels of l^perp (l = <(0,0,1,0)>). Floating point only."""
import numpy as np
from multiprocessing import Pool
from scipy.optimize import least_squares
from engine.core import random_state, to_x, char, N
from analysis.team_analytic_r6_perpline import MASK
from analysis.team_analytic_r6_zfeas import mask_through_l, lines2
IDX = np.nonzero(MASK.ravel())[0]

def res(x, idx):
    psi = x[:N] + 1j * x[N:]
    n2 = np.vdot(psi, psi).real
    a2 = np.abs(char(psi).ravel()[idx]) ** 2 / n2 ** 2
    return np.r_[a2 - 1 / 26, 10 * (n2 - 1)]

def job(args):
    seed, idx = args
    rng = np.random.default_rng(seed); best = (9, None)
    for k in range(60):
        x0 = to_x(random_state(rng)) if (k % 3 == 0 or best[1] is None) else best[1] + 0.05 * rng.normal(size=2 * N)
        r = least_squares(res, x0, args=(idx,), method="lm", xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
        v = float((r.fun[:-1] ** 2).sum())
        if v < best[0]: best = (v, r.x)
    return best

if __name__ == "__main__":
    idx5 = np.nonzero(mask_through_l(lines2[:5]).ravel())[0]
    with Pool(4) as p:
        for name, idx in (("l-perp (6 Lagrangians, 124 labels)", IDX), ("5 Lagrangians (104 labels)", idx5)):
            out = p.map(job, [(s, idx) for s in range(8)])
            vals = sorted(o[0] for o in out)
            print(name, ": best V over 8x60 LM/basin-hop runs:", vals)

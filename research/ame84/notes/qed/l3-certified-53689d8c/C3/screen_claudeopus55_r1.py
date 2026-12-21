"""NUMERICAL screening of ten-orbit subsystems on the literal flat slice of V_{-i}.

Minimises F_I(U) = sum_{C in I} e_C^2 over U(32)^8 (exact block parametrisation, so the
cycle cut 0246 is exactly flat and the twist is exact), with L-BFGS in Cayley charts that
are recentred every INNER iterations. Seeds are Haar-random blocks. The same seeds are used
for the candidate I0 and for the four ten-orbit controls that are exactly feasible by the
graph witnesses of L3/transport_verify_r1.out. Nothing here is a proof.

usage: python screen_claudeopus55_r1.py SETNAME[,SETNAME...] SEED0 NSEEDS OUTER INNER
"""
import sys
import time

import numpy as np
from scipy.optimize import minimize

from c3_common_claudeopus55_r1 import (CONTROLS, I0, I1, TESTS, CayleyProblem, U_from_blocks,
                                        cut_errors_sq, haar, psi_from_U)

SETS = {"I0": I0, "I1": I1, "ALL12": TESTS, **CONTROLS}


def descend(cuts, W, outer, inner, log=None):
    hist = []
    for k in range(outer):
        prob = CayleyProblem(cuts, W)
        res = minimize(prob.fg, np.zeros(16384), jac=True, method="L-BFGS-B",
                       options={"maxiter": inner, "maxcor": 30, "gtol": 1e-14, "ftol": 1e-16})
        W, _ = prob.blocks(res.x)
        # re-orthonormalise (Cayley is exactly unitary up to rounding)
        W = [np.linalg.qr(w)[0] @ np.diag(np.diag(np.linalg.qr(w)[1]) / abs(np.diag(np.linalg.qr(w)[1])))
             for w in W]
        hist.append(res.fun)
        if log:
            log(k, res.fun, res.nit)
        if res.fun < 1e-20 or (k >= 2 and hist[-3] - hist[-1] < 1e-9 * max(hist[-1], 1e-30)):
            break
    return W, hist


def main():
    names = sys.argv[1].split(",")
    seed0, nseeds, outer, inner = map(int, sys.argv[2:6])
    for s in range(seed0, seed0 + nseeds):
        rng = np.random.default_rng(10_000 + s)
        Wstart = [haar(32, rng) for _ in range(8)]
        for nm in names:
            cuts = SETS[nm]
            t0 = time.time()
            W, hist = descend(cuts, Wstart, outer, inner)
            psi = psi_from_U(U_from_blocks(W)).ravel()
            e = dict(zip(TESTS, cut_errors_sq(psi, TESTS)))
            inset = [e[c] for c in cuts]
            print(f"seed {s} set {nm}: F={hist[-1]:.6e} after {len(hist)} charts; "
                  f"max e_C^2 in set {max(inset):.4e}; worst cut {max(cuts, key=lambda c: e[c])}; "
                  f"F trajectory {[float(f'{h:.4g}') for h in hist[::max(1, len(hist)//6)]]}; "
                  f"time {time.time()-t0:.0f}s", flush=True)
            print("    per-orbit e^2 (all 12):", " ".join(f"{c}:{e[c]:.3e}" for c in TESTS), flush=True)


if __name__ == "__main__":
    main()

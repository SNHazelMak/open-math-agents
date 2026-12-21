"""NUMERICAL matched-control screening started at the literal graph witnesses.

From a witness w (exact zero of one feasible ten-orbit set), perturbed by exp(eps*X) on each
block, minimise F_S for: two *feasible* ten-orbit controls S that w fails on exactly one
orbit (zeros exist by other witnesses), and the candidates I0, I1 that w also fails on exactly
one orbit. Same seeds and optimiser for all. Evidence only; not a proof of anything.

usage: python witness_screen_claudeopus55_r1.py WITNESSKEY EPS SEED0 NSEEDS OUTER INNER
"""
import sys
import time
from pathlib import Path

import numpy as np
from scipy.linalg import expm

from c3_common_claudeopus55_r1 import CONTROLS, I0, I1, TESTS, U_from_blocks, cut_errors_sq, psi_from_U, skew
from screen_claudeopus55_r1 import descend

HERE = Path(__file__).resolve().parent
WIT = dict(np.load(HERE / "witnesses_claudeopus55_r1.npz"))
SETS = {"I0": I0, "I1": I1, **CONTROLS}


def main():
    key = sys.argv[1]
    eps = float(sys.argv[2])
    seed0, nseeds, outer, inner = map(int, sys.argv[3:7])
    W0 = list(WIT[key])
    e0 = dict(zip(TESTS, cut_errors_sq(psi_from_U(U_from_blocks(W0)).ravel(), TESTS)))
    names = [n for n, S in SETS.items() if sum(e0[c] > 1e-9 for c in S) == 1]
    print(f"start witness {key}; eps {eps}; objectives failing exactly one orbit at start: {names}", flush=True)
    for s in range(seed0, seed0 + nseeds):
        rng = np.random.default_rng(20_000 + s)
        Wp = [w @ expm(eps * skew(rng.normal(size=(32, 32)) + 1j * rng.normal(size=(32, 32))) / np.sqrt(64))
              for w in W0]
        for nm in names:
            cuts = SETS[nm]
            t0 = time.time()
            W, hist = descend(cuts, Wp, outer, inner)
            e = dict(zip(TESTS, cut_errors_sq(psi_from_U(U_from_blocks(W)).ravel(), TESTS)))
            print(f"seed {s} {nm:12s} F(after chart 1)={hist[0]:.4e} -> F={hist[-1]:.4e} ({len(hist)} charts, "
                  f"{time.time()-t0:.0f}s); max in-set e^2 {max(e[c] for c in cuts):.3e} at "
                  f"{max(cuts, key=lambda c: e[c])}", flush=True)
            print("    all 12:", " ".join(f"{c}:{e[c]:.2e}" for c in TESTS), flush=True)
            if hist[-1] < 1e-10:
                np.save(HERE / f"zero_{nm}_{key}_{s}_claudeopus55_r1.npy", np.array(W))


if __name__ == "__main__":
    main()

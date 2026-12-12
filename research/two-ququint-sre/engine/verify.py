"""High-precision re-verification of P(psi) (mpmath, 60 digits) for a claimed counterexample.

A float state psi is rounded to a rational-ish complex vector (exact decimal strings), and P is evaluated directly from
the definition with omega = exp(2 pi i/5) at 60 digits.  Because P is a continuous polynomial in psi, the value for the
rounded vector is a valid witness (the rounded vector itself is the counterexample; normalisation is done in mpmath).

  py -m engine.verify path\\to\\state.npy
"""
from __future__ import annotations

import sys

import mpmath as mp
import numpy as np

mp.mp.dps = 60
D, N = 5, 25


def purity_mp(psi_strs):
    psi = [mp.mpc(mp.mpf(r), mp.mpf(i)) for r, i in psi_strs]
    n2 = mp.fsum(abs(z) ** 2 for z in psi)
    om = [mp.expjpi(mp.mpf(2 * k) / D) for k in range(D)]
    idx = lambda a, b: (a % D) * D + (b % D)
    tot = mp.mpf(0)
    for u1 in range(D):
        for u2 in range(D):
            f = {}
            for x1 in range(D):
                for x2 in range(D):
                    f[(x1, x2)] = mp.conj(psi[idx(x1 + u1, x2 + u2)]) * psi[idx(x1, x2)]
            for v1 in range(D):
                for v2 in range(D):
                    c = mp.fsum(f[(x1, x2)] * om[(v1 * x1 + v2 * x2) % D] for x1 in range(D) for x2 in range(D))
                    tot += abs(c) ** 4
    return tot / 25 / n2 ** 4


def verify(psi, digits=12):
    psi = np.asarray(psi, complex).ravel()
    psi = psi / np.linalg.norm(psi)
    strs = [(f"{z.real:.{digits}e}", f"{z.imag:.{digits}e}") for z in psi]
    P = purity_mp(strs)
    gap = P - mp.mpf(49) / 625
    return {"P": mp.nstr(P, 30), "gap": mp.nstr(gap, 15), "below_target": bool(gap < 0), "psi": strs}


if __name__ == "__main__":
    r = verify(np.load(sys.argv[1]))
    print({k: v for k, v in r.items() if k != "psi"})

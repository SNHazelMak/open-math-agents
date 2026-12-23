"""Fast complete (i)-sieve for fixed inner prefix (b_1..b_{L-1}), all last digits t, all q, classifying unit vs
non-unit eta (r03 C-nonunit C1: eta in Z[omega] iff t P' | 2 be de and P' | E).
(i):  q (E t + G0) = H t^2,  G0 = 2 be de, H = 2 al ga;  W := E t + G0 divides H G0^2 (r01 B-chain C8 / Mapika).
Factorisation of H G0^2 is assembled from factorint of al, be, ga, de separately.
usage: py -X utf8 nonunit_sieve.py L B
"""
import sys, time
from math import gcd
from fractions import Fraction as F
import sympy
from blib import sqsplit, lam, cond_i
from e2_stats import T_of


def fmerge(*fs):
    out = {}
    for f, m in fs:
        for p, e in f.items():
            out[p] = out.get(p, 0) + e*m
    return out


def divisors_from(fac):
    ds = [1]
    for p, e in fac.items():
        ds = [d*int(p)**i for d in ds for i in range(int(e)+1)]
    return ds


def solve_prefix(pre):
    al, be, ga, de = T_of(list(pre))
    E = al*de + be*ga; G0 = 2*be*de; H = 2*al*ga
    fac = fmerge((sympy.factorint(2), 3), (sympy.factorint(al), 1), (sympy.factorint(ga), 1),
                 (sympy.factorint(be), 2), (sympy.factorint(de), 2))
    out = []
    lo = G0 + E*pre[-1]
    for W in divisors_from(fac):
        if W < lo or (W - G0) % E: continue
        t = (W - G0)//E
        if (H*t*t) % W: continue
        q = H*t*t//W
        if q <= t: continue
        out.append((t, q))
    return out, (al, be, ga, de, E)


if __name__ == '__main__':
    L = int(sys.argv[1]); BM = int(sys.argv[2])
    t0 = time.time(); nsol = 0; nonunit = []; byn = {}
    def rec(pre):
        global nsol
        if len(pre) == L-1:
            sols, (al, be, ga, de, E) = solve_prefix(pre)
            P = 1
            for x in pre: P *= x
            for t, q in sols:
                nsol += 1
                w = tuple(pre) + (t,)
                integral = (2*be*de) % (t*P) == 0 and E % P == 0
                if integral:
                    X = E//P - q*((2*be*de)//(t*P)); Y = (2*be*de)//(t*P)
                    A, B, n = 1, 0, 0
                    while (A, B) != (X, Y):
                        A, B = A + q*B, A + (q+1)*B; n += 1
                        assert n < 60
                    byn[n] = byn.get(n, 0) + 1
                else:
                    assert cond_i(w, q)
                    c, u = sqsplit(q*(q+4)); n0 = (lam(w, q)/c).numerator
                    nonunit.append((w, q, n0))
            return
        lo = pre[-1] if pre else 1
        for x in range(lo, BM+1): rec(pre + [x])
    rec([])
    print('L=%d, b_1..b_{L-1} <= %d (t unrestricted): %d ordered (i)-solutions; unit branches by n: %s; '
          'NON-UNIT: %d   time %.1fs' % (L, BM, nsol, dict(sorted(byn.items())), len(nonunit), time.time()-t0))
    for x in nonunit[:50]: print('  non-unit', x)

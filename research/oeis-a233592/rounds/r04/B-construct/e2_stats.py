"""E2: statistics of a0/b_1 over the (i)-solution corpus (divisor sieve, copied from r01 B-chain clean.py).
usage: py -X utf8 e2_stats.py L BMAX
"""
import sys, sympy
from math import gcd
from fractions import Fraction as F
from blib import sqsplit, lam, cond_i


def T_of(prefix):
    al, be, ga, de = 1, 1, 1, 0
    for x in prefix:
        al, be, ga, de = al*x + be, al*x, ga*x + de, ga*x
    return al, be, ga, de


def lastdigits(prefix):
    al, be, ga, de = T_of(prefix)
    E = al*de + be*ga
    H = 2*al*ga; G0 = 2*be*de
    out = []
    for W in sympy.divisors(H*G0*G0):
        if W <= G0 or (W - G0) % E: continue
        b = (W - G0)//E
        if b < prefix[-1]: continue
        if (H*b*b) % W: continue
        q = H*b*b//W
        if q <= b: continue
        out.append((b, q))
    return out


if __name__ == '__main__':
    L = int(sys.argv[1]); BMAX = int(sys.argv[2])
    rows = []
    def rec(prefix):
        if len(prefix) == L-1:
            for b, q in lastdigits(prefix):
                w = tuple(prefix + [b])
                c, u = sqsplit(q*(q+4))
                lm = lam(w, q)
                al, be, ga, de = T_of(prefix)
                assert lm == F(2*ga*b - q*de, be) == F(q*(ga*b+2*de), al*b)
                r = lm/c
                rows.append((F(r.numerator, w[0]), r.numerator, w, q, c, u, lm))
            return
        lo = prefix[-1] if prefix else 1
        for x in range(lo, BMAX+1):
            rec(prefix+[x])
    rec([])
    rows.sort()
    print('L', L, 'BMAX', BMAX, 'solutions', len(rows))
    for row in rows[:25]:
        print('a0/b1=%s a0=%d word=%s q=%d c=%d u=%d lambda=%s' % (row[0], row[1], row[2], row[3], row[4], row[5], row[6]))

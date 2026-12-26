"""Referee: brute check of the n=4 second-branch classification (NB6-8 / C6) and C2 data."""
from math import isqrt, gcd
from fractions import Fraction as Q
import sys

E = int(sys.argv[1]) if len(sys.argv) > 1 else 300
sols = []
for a in range(1, E + 1):
    for b in range(a, E + 1):
        X = (a + 1) * b + a
        for e in range(b, E + 1):
            Vs = (b + 1) * e + b
            num = 2 * X * Vs
            if num % b:
                continue
            Qv = num // b
            # x(x+3) = Qv
            s = isqrt(4 * Qv + 9)
            if s * s != 4 * Qv + 9 or (s - 3) % 2:
                continue
            x = (s - 3) // 2
            tn = 2 * e * X * (b + 1)
            td = b * (x + 2)
            if tn % td:
                continue
            t = tn // td
            if e <= t < x:
                sols.append((a, b, e, t, x))
print('second-branch words with a<=b<=e<=%d:' % E, sols)

def regs(ds):
    A, B, C, D = 1, 0, 0, 1
    for z in ds:
        A, B, C, D = (A + B) * z, A, (C + D) * z, C
    return A, B, C, D
for ds, x in (((8, 8, 15, 50), 52), ((33, 33, 34, 280), 287)):
    A, B, C, D = regs(ds)
    assert x * (A * D + B * C + 2 * B * D) == 2 * A * C
    print(ds, x, 'ratio', Q(A * (A + 2 * B), C * (C + 2 * D)), 'gap', A - C, 2 * D, 'x parity', x % 2)

import sys
from math import isqrt, gcd
from fractions import Fraction as Fr
from lib import orbit, sqf, primes, vpf
# H12: far-gap pairs (even q); trace defect Delta_N = rational part of preimage of alpha_q under first N true digits.
QMAX = int(sys.argv[1]); NMAX = int(sys.argv[2])
pairs = 0; fails = 0; ex = []; lenfilter = 0
for q in range(2, QMAX + 1, 2):
    T = q * (q + 4)
    u = sqf(T)
    c = isqrt(T // u)
    if c == 1:
        continue
    for j in range(1, c):
        m = isqrt(j * j * u)
        w = j * (q + 2) - c * m
        if not (2 * j < w <= c + 1) or (j * (q + 2)) % w == 0:
            continue
        ps = [p for p in primes(w // gcd(w, 2 * j))]
        if not ps:
            continue
        pairs += 1
        k = j * j * u
        orb = orbit(k, NMAX)
        bs = [o[1] for o in orb]
        D = T

        def inv(x):
            n = x[0] * x[0] - x[1] * x[1] * D
            return (x[0] / n, -x[1] / n)
        bad = []
        for N in range(1, NMAX + 1):
            r = (Fr(q, 2), Fr(1, 2))
            for b in reversed(bs[:N]):
                ir = inv(r)
                r = (b * (1 + ir[0]), b * ir[1])
            Delta = r[0]
            if N == 1:
                if Delta.numerator % w:
                    lenfilter += 1
            for p in ps:
                if vpf(Delta, p) >= 0:
                    bad.append((N, p, Delta))
        if bad:
            fails += 1
            if len(ex) < 6:
                ex.append((q, j, c, u, w, k, bs[:4], bad[:3]))
print('far-gap pairs with p', pairs, 'pairs with some N, p having v_p(Delta_N)>=0:', fails, 'length-1 numerator not divisible by w:', lenfilter)
for e in ex:
    print(e)

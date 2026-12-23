import sys
from math import gcd
from fractions import Fraction as Fr
import sympy
from lib import primes
# H11 (Mapika test, word includes m=b_0). Non-distinguished divisors: is k ever integral?
# mechanism claim: k's denominator contains a prime of W/gcd(W,W_dist).
L = int(sys.argv[1]); CAP = int(sys.argv[2])
stats = dict(nondist=0, kint=0, mech_fail=0, dist=0)
ex = []


def rec(word):
    if len(word) == L:
        A, B, C, D = 1, 0, 0, 1
        for w in word:
            A, B, C, D = A * w + B, A * w, C * w + D, C * w
        E = A * D + B * C; G = 2 * B * D; H = 2 * A * C
        delta = abs(A * D - B * C)
        Wd = None
        if G % delta == 0:
            td = G // delta
            Wd = E * td + G
        for W in sympy.divisors(H * G * G):
            if W <= G or (W - G) % E:
                continue
            t = (W - G) // E
            if t < word[-1] or (H * t * t) % W:
                continue
            q = H * t * t // W
            if q <= t:
                continue
            k = Fr(A * (A * t + 2 * B), C * (C * t + 2 * D))
            if W == Wd:
                stats['dist'] += 1
                continue
            stats['nondist'] += 1
            if k.denominator == 1:
                stats['kint'] += 1
                ex.append(('INT k', word, t, q, k))
            if Wd:
                lam = W // gcd(W, Wd)
                if not (primes(lam) & primes(k.denominator)):
                    stats['mech_fail'] += 1
                    if len(ex) < 12:
                        ex.append(('mech', word, t, q, k, 'W/gcd', lam))
        return
    lo = word[-1] if word else 1
    for x in range(lo, CAP + 1):
        rec(word + [x])


rec([])
print(stats)
for e in ex[:12]:
    print(e)

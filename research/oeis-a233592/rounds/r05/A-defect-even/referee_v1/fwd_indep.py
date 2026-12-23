"""Referee's independent forward scan (no early exit) for C3.
For every a in [lo,hi], 1<=g<=2a with g not dividing 2a^2, k=a^2+g:
compute b_1..b_6 of the genuine Blazys orbit exactly and test whether
z = a*b_1*...*b_{L-2}/ga_{L-1} is an integer for L=6 and L=8.
"""
from math import isqrt, gcd
import sys


def scan(lo, hi):
    nk = hits = 0
    for a in range(lo, hi + 1):
        for g in range(1, 2 * a + 1):
            if (2 * a * a) % g == 0:
                continue
            nk += 1
            k = a * a + g
            # x_1 = a/(sqrt k - a) = (a*a + a sqrt k)/g ; keep x=(P+Q sqrt k)/R, Q,R>0
            P, Q, R = a * a, a, g
            digits = []
            for _ in range(6):
                b = (P + isqrt(Q * Q * k)) // R
                digits.append(b)
                # x - b = (P - bR + Q sqrt k)/R ; next = b R/(P-bR + Q sqrt k)
                e = P - b * R
                den = Q * Q * k - e * e
                assert den > 0
                P, Q, R = -b * R * e, b * R * Q, den
                gg = gcd(gcd(P, Q), R)
                P, Q, R = P // gg, Q // gg, R // gg
            assert all(digits[i] <= digits[i + 1] for i in range(5)) and digits[0] >= a
            ga = [0, 1]
            bb = [1] + digits
            for j in range(1, 7):
                ga.append(bb[j] * ga[j] + bb[j - 1] * ga[j - 1])
            for L in (6, 8):
                p = 1
                for x in digits[:L - 2]:
                    p *= x
                if (a * p) % ga[L - 1] == 0:
                    hits += 1
                    print('HIT', a, g, L, digits)
    print('radicands', nk, 'hits', hits)


if __name__ == '__main__':
    scan(int(sys.argv[1]), int(sys.argv[2]))

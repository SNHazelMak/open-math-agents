"""Exact check of Lemma P4 (s2 report) on every genuine Pell-side event.

For non-good k = a^2 + gap (a <= AMAX) compute the exact Blazys complete quotients x_i = (X + Y sqrt k)/Z.
A Pell-side event at length L is a prefix w_0..w_{L-2} whose reduced convergent N/h = A'/C' satisfies
    even L: R = k h^2 - N^2 > 0,  R | 4 gcd(k, N^2)      (then q = 4N^2/R)
    odd  L: R = N^2 - k h^2 > 0,  R | 4 gcd(k, N^2)      (then q = 4kh^2/R)
with q(q+4) = c^2 u, k = j^2 u.  Lemma P4 asserts the exact formula for the next complete quotient
    even L: x_{L-1} = z alpha / (2A') - D'/C',          z = pi'/C'   (rational)
    odd  L: x_{L-1} = z (alpha + 2) / (2 j C') - D'/C',  z = j pi'/A'  (rational)
with alpha = (q + c sqrt u)/2 = (q + (c/j) sqrt k)/2.  Checked exactly in Q(sqrt k) (pairs of Fractions).
Usage: py -X utf8 -B p4check.py AMAX M
"""
import sys
from fractions import Fraction as Fr
from math import gcd, isqrt


def split(k):
    u, H, m, p = 1, 1, k, 2
    while p * p <= m:
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        H *= p ** (e // 2)
        if e % 2:
            u *= p
        p += 1
    return u * m, H


def main(amax, M):
    events = ok = bint = 0
    bden = {}
    for a in range(2, amax + 1):
        for gap in range(1, 2 * a + 1):
            if (2 * a * a) % gap == 0:
                continue
            k = a * a + gap
            u, j = split(k)
            X, Y, Z = 0, 1, 1
            A, B, C, D = 1, 0, 0, 1
            pi = 1
            for i in range(M):
                b = (X + isqrt(k * Y * Y)) // Z
                v = X - b * Z
                X, Y, Z = -b * Z * v, b * Z * Y, k * Y * Y - v * v
                cc = gcd(gcd(X, Y), Z)
                X, Y, Z = X // cc, Y // cc, Z // cc
                # now (X + Y sqrt k)/Z = x_{i+1}; prefix w_0..w_i has length i+1 = L-1
                A, B, C, D = A * b + B, A * b, C * b + D, C * b
                pi *= b
                L = i + 2
                if L < 5:
                    continue
                g = gcd(A, C)
                N, h = A // g, C // g
                R = k * h * h - N * N if L % 2 == 0 else N * N - k * h * h
                if R <= 0 or (4 * gcd(k, N * N)) % R:
                    continue
                q = 4 * N * N // R if L % 2 == 0 else 4 * k * h * h // R
                c2, r = divmod(q * (q + 4), u)
                c = isqrt(c2)
                assert r == 0 and c * c == c2
                events += 1
                if L % 2 == 0:
                    z = Fr(pi, C)
                    rat = z * q / (4 * A) - Fr(D, C)
                    irr = z * c / (4 * A * j)
                else:
                    z = Fr(j * pi, A)
                    rat = z * (q + 4) / (4 * j * C) - Fr(D, C)
                    irr = z * c / (4 * j * C * j)
                beta = (z * q / (2 * A) - Fr(D, C)) if L % 2 == 0 else (z * (q + 2) / (2 * j * C) - Fr(D, C))
                bint += beta.denominator == 1
                bden[L] = bden.get(L, []) + [beta.denominator]
                if rat == Fr(X, Z) and irr == Fr(Y, Z):
                    ok += 1
                else:
                    print('MISMATCH', k, L)
    print('Pell-side events', events, 'formula exact', ok, 'beta integral', bint)
    for L in sorted(bden):
        ds = sorted(bden[L])
        print('L', L, 'events', len(ds), 'beta denominators min/median/max', ds[0], ds[len(ds)//2], ds[-1])


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]))

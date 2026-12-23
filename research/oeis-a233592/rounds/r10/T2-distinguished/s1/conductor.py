"""Conductor evolution along genuine Blazys orbits of sqrt k.

x_i = (X + Y sqrt k)/Z; primitive minimal form (Z^2, -2XZ, X^2-kY^2)/g, discriminant 4kY^2Z^2/g^2,
so the conductor ratio is rho_i = f_i/f_0 = Y Z / g  (g = gcd of the three coefficients).
Prints, for small k, the digits and rho_i, and tests simple divisibility hypotheses.
"""
from math import gcd, isqrt
from fractions import Fraction as Fr
from sys import argv


def orbit(k, M):
    X, Y, Z = 0, 1, 1
    out = []
    for _ in range(M):
        g = gcd(gcd(Z * Z, 2 * X * Z), X * X - k * Y * Y)
        rho = Fr(Y * Z, g)
        b = (X + isqrt(k * Y * Y)) // Z
        out.append((b, rho))
        v = X - b * Z
        X, Y, Z = -b * Z * v, b * Z * Y, k * Y * Y - v * v
        c = gcd(gcd(X, Y), Z)
        X, Y, Z = X // c, Y // c, Z // c
    return out


if __name__ == '__main__':
    K = int(argv[1]) if len(argv) > 1 else 60
    M = int(argv[2]) if len(argv) > 2 else 7
    from collections import Counter
    C = Counter()
    for k in range(2, K):
        if isqrt(k) ** 2 == k:
            continue
        o = orbit(k, M)
        # hypothesis H1: rho_{i+1} divides b_i * rho_i (always true: f_{i+1}=f_i b_i/gamma_i) -> check gamma integrality
        for i in range(M - 1):
            r = o[i + 1][1] / o[i][1]
            gam = Fr(o[i][0]) / r
            C['gamma_int' if gam.denominator == 1 else 'gamma_nonint'] += 1
            C['ratio>1' if r > 1 else ('ratio=1' if r == 1 else 'ratio<1')] += 1
        if k < int(argv[3]) if len(argv) > 3 else k < 30:
            print(k, [(b, str(r)) for b, r in o])
    print(C)

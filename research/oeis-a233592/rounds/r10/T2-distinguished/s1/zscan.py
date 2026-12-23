"""Genuine-orbit scan: how often is the distinguished z integral, ignoring all tail conditions?

For non-good nonsquare k = a^2+g (1<=g<=2a, g not dividing 2a^2), compute the Blazys digits
w_0..w_{M-1} of sqrt k exactly and test, for every L <= M:
  even L: z = a*T(I)/P(I), I = (w_2..w_{L-2})          (NB19 C1 / r08-test1 C3 inner list)
  odd  L: z = H*T(I)/P(I), I = (w_1..w_{L-2}), k = u H^2, u squarefree
P(I) = path continuant (1,1) prod M(d) (1,0)^T, T = product.
Usage: py -X utf8 zscan.py A0 A1 M
"""
from math import gcd, isqrt
from sys import argv


def split(k):
    """return (u,H) with k = u H^2, u squarefree"""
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
    u *= m
    return u, H


def digits(k, M):
    X, Y, Z = 0, 1, 1
    out = []
    for _ in range(M):
        b = (X + isqrt(k * Y * Y)) // Z
        out.append(b)
        v = X - b * Z
        X, Y, Z = -b * Z * v, b * Z * Y, k * Y * Y - v * v
        c = gcd(gcd(X, Y), Z)
        X, Y, Z = X // c, Y // c, Z // c
    return out


def PT(I):
    # P via column recursion: vector (x,y) = prod M(d) (1,0)^T, P = x+y
    x, y = 1, 0
    for d in reversed(I):
        x, y = d * x + d * y, x
    return x + y


def main(A0, A1, M):
    hits = {}
    tot = 0
    for a in range(A0, A1 + 1):
        for g in range(1, 2 * a + 1):
            if (2 * a * a) % g == 0:
                continue
            k = a * a + g
            tot += 1
            w = digits(k, M)
            u, H = split(k)
            for L in range(4, M + 1):
                if L % 2 == 0:
                    I = w[2:L - 1]
                    num = a
                else:
                    I = w[1:L - 1]
                    num = H
                T = 1
                for d in I:
                    T *= d
                P = PT(I)
                if (num * T) % P == 0:
                    hits.setdefault(L, []).append((k, w[:L]))
    print('radicands', tot)
    for L in sorted(hits):
        print('L', L, 'count', len(hits[L]), 'examples', hits[L][:6])


if __name__ == '__main__':
    main(int(argv[1]), int(argv[2]), int(argv[3]))

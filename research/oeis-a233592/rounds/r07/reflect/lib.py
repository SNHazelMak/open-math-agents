from math import isqrt, gcd
from functools import reduce
from fractions import Fraction as Fr


def step(F):
    A, B, C = F
    r = isqrt(B * B + 4 * A * C)
    b = (B + r) // (2 * A)
    D = C + B * b - A * b * b
    M = 2 * A * b - B
    G = (D, b * M, A * b * b)
    e = reduce(gcd, G)
    return b, (G[0] // e, G[1] // e, G[2] // e), e


def orbit(k, n):
    """list of (form_i, b_i, e_{i+1}) for i=0..n-1"""
    F = (1, 0, k)
    out = []
    for _ in range(n):
        b, G, e = step(F)
        out.append((F, b, e))
        F = G
    return out


def isgood(k):
    a = isqrt(k)
    g = k - a * a
    return g > 0 and (2 * a * a) % g == 0


def sqf(n):
    u = 1
    d = 2
    while d * d <= n:
        while n % (d * d) == 0:
            n //= d * d
        if n % d == 0:
            u *= d
            n //= d
        d += 1
    return u * n


def sqrtfr(x):
    x = Fr(x)
    n, d = x.numerator, x.denominator
    rn, rd = isqrt(n), isqrt(d)
    assert rn * rn == n and rd * rd == d, x
    return Fr(rn, rd)


def vp(n, p):
    n = abs(n)
    if n == 0:
        return 99
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def vpf(x, p):
    x = Fr(x)
    return vp(x.numerator, p) - vp(x.denominator, p)


def primes(n):
    n = abs(n)
    f = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            f.add(d)
            n //= d
        d += 1
    if n > 1:
        f.add(n)
    return f


def minimal_a(n):
    a = 1
    p = 2
    m = n
    while p * p <= m:
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        a *= p ** ((e + 1) // 2)
        p += 1
    if m > 1:
        a *= m
    return a

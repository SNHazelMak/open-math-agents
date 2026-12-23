"""(i)-solutions: does den(X) always have a prime factor > 2X?"""
from fractions import Fraction as F
from math import isqrt
import sys

def mul(u, v, D):
    return (u[0] * v[0] + u[1] * v[1] * D, u[0] * v[1] + u[1] * v[0])

def inv(u, D):
    n = u[0] * u[0] - u[1] * u[1] * D
    return (u[0] / n, -u[1] / n)

def chain(q, digs):
    D = q * (q + 4)
    r = (F(q, 2), F(1, 2))
    for b in reversed(digs):
        ir = inv(r, D)
        r = (b * (1 + ir[0]), b * ir[1])
    return r

def max_prime_factor(n):
    n = abs(n)
    if n <= 1:
        return 1
    best = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            best = p
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        best = max(best, n)
    return best

def search(qmax, L, bmax):
    hits = 0
    counterex = []
    bigX = []
    for q in range(2, qmax):
        D = q * (q + 4)
        def rec(prefix, lo):
            nonlocal hits
            if len(prefix) == L:
                x, y = chain(q, prefix)
                if (2 * x + 1) ** 2 - 4 * y * y * D == 1:
                    hits += 1
                    n, d = x.numerator, x.denominator
                    g = abs(n.numerator) if False else 1
                    # Fraction already reduced
                    n, d = abs(x.numerator), abs(x.denominator)
                    p = max_prime_factor(d)
                    twoX = 2 * x
                    if p <= twoX:
                        counterex.append((q, tuple(prefix), x, p, twoX))
                    if x >= 1 and len(bigX) < 12:
                        bigX.append((q, tuple(prefix), x, p, twoX))
                return
            hi = min(q, bmax)
            for b in range(lo, hi):
                rec(prefix + [b], b)
        rec([], 1)
    print("L", L, "qmax", qmax, "bmax", bmax, "hits", hits, "counterex", len(counterex))
    print("counterex", counterex[:8])
    print("bigX", bigX[:8])

if __name__ == "__main__":
    # length 3: full for q<40 is feasible if b<q, 39^3 is too big. bmax 12, q<30
    search(25, 3, 12)
    search(18, 4, 8)

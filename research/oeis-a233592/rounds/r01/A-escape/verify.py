"""Exact small cases for A-escape (standard library only)."""

from collections import Counter
from math import gcd, isqrt


def split(n):
    c = 1
    p = 2
    while p * p <= n:
        while n % (p * p) == 0:
            c *= p
            n //= p * p
        p += 1
    return c, n


def check(q, c, u, j):
    # x_i = (A + B sqrt(u)) / C.  B and C are positive.
    A, B, C = 0, j, 1
    for i in range(1000):
        b = (A + isqrt(B * B * u)) // C
        if b > q:
            return "escape", i
        if 2 * A == b * C and B * B * u == A * A + b * C * C:
            assert b < q and i <= 2, (q, c, u, j, i, b)
            return "lower", i
        F = b * C - A
        A, B, C = b * C * F, b * C * B, B * B * u - F * F
        z = gcd(A, B, C)
        A, B, C = A // z, B // z, C // z
        assert B > 0 and C > 0
    raise AssertionError((q, c, u, j))


all_cases = Counter()
small = Counter()
latest = {}
for q in range(2, 10_001):
    c, u = split(q * (q + 4))
    assert u > 1 and c * c * u == q * (q + 4)
    for j in range(1, c):
        if j * q % c == 0:
            continue
        result, step = check(q, c, u, j)
        all_cases[result] += 1
        if c <= 7:
            assert result == "escape"
            small[c] += 1
        for label in (["all", "small"] if c <= 7 else ["all"]):
            if label not in latest or step > latest[label][0]:
                latest[label] = (step, q, c, u, j)

print("q <= 10000, nonintegral jq/c:", dict(all_cases))
print("c <= 7 escapes:", dict(sorted(small.items())))
print("Latest (step, q, c, u, j):", latest)

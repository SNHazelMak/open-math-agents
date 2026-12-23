"""Independent re-check of C4 (and numeric sanity checks of C3, C9, C10).

Candidates are enumerated without the (c, j) parametrisation: for each q,
u = squarefree part of q(q+4) (sympy factorint), k = m^2 u < (q+1)^2.
"Integral" means kq = M^2 (q+4) for an integer M (upstream square_ratio).
Orbits use x = r + s*sqrt(k) with Fractions and an exact sign test.
"""
from fractions import Fraction as F
from math import isqrt
from collections import Counter
import sys
from sympy import factorint


def sgn(r, s, k):
    # sign of r + s sqrt(k), k nonsquare
    if s == 0:
        return (r > 0) - (r < 0)
    if r >= 0 and s > 0:
        return 1
    if r <= 0 and s < 0:
        return -1
    # opposite signs: compare r^2 with s^2 k
    d = r * r - s * s * k
    if s > 0:  # r < 0
        return -1 if d > 0 else 1
    return 1 if d > 0 else -1


def floor_q(r, s, k):
    approx = r + s * F(isqrt(k * 10**12), 10**6)
    n = int(approx // 1) - 2
    while sgn(r - (n + 1), s, k) >= 0:
        n += 1
    while sgn(r - n, s, k) < 0:
        n -= 1
    return n


def run(q, k, maxit=200):
    r, s = F(0), F(1)
    digits = []
    for i in range(maxit):
        b = floor_q(r, s, k)
        digits.append(b)
        if b > q:
            return "escape", i, digits
        # fixed point: x^2 = b x + b
        # (r + s t)^2 = r^2 + s^2 k + 2 r s t
        if 2 * r * s == b * s and r * r + s * s * k == b * r + b:
            return ("tail" if b == q else "lower"), i, digits
        # next: b / (x - b) = b (x' - b) / N(x - b)
        R = r - b
        N = R * R - s * s * k
        r, s = b * R / N, -b * s / N
    raise RuntimeError((q, k))


def sqf(n):
    u = 1
    c = 1
    for p, e in factorint(n).items():
        if e % 2:
            u *= p
        c *= p ** (e // 2)
    return u, c


def is_odd_prime_power(n):
    f = factorint(n)
    return len(f) == 1 and 2 not in f


Q = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
cnt = Counter()
small = Counter()
lower_info = []
for q in range(2, Q + 1):
    u, c = sqf(q * (q + 4))
    m = 1
    while m * m * u < (q + 1) ** 2:
        k = m * m * u
        M2, rem = divmod(k * q, q + 4)
        integral = rem == 0 and isqrt(M2) ** 2 == M2
        if not integral:
            res, i, dg = run(q, k)
            cnt[res] += 1
            if c <= 7:
                small[(c, res)] += 1
            if res == "lower":
                a = isqrt(k)
                w = m * (q + 2) - c * a
                lower_info.append((q, c, u, m, i, dg[-1], w, (q + 4) % (c * c) == 0,
                                   is_odd_prime_power(c)))
            assert res != "tail", (q, k)
        m += 1
print("Q =", Q, dict(cnt))
print("c<=7:", dict(sorted(small.items())))
print("lower: min c =", min(x[1] for x in lower_info))
print("lower with c^2 | q+4:", [x for x in lower_info if x[7]])
print("lower with odd prime power c:", [x for x in lower_info if x[8]])
print("lower with w <= 3j:", [x for x in lower_info if x[6] <= 3 * x[3]])
print("lower max index:", max(x[4] for x in lower_info))
print("lower tail p < 2q/5 always:", all(5 * x[5] < 2 * x[0] for x in lower_info))
print("first few lower:", lower_info[:8])

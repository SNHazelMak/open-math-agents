"""Norm(x_i - alpha) along a candidate orbit: look for a telescoping formula."""
from fractions import Fraction as F
from math import isqrt, gcd

def sq_mul_sf(n):
    c, u, m, p = 1, 1, n, 2
    while p * p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2:
                u *= p
        p = 3 if p == 2 else p + 2
    if m > 1:
        r = isqrt(m)
        if r * r == m:
            c *= r
        else:
            u *= m
    return c, u

def run(q, j, steps=6):
    c, u = sq_mul_sf(q * (q + 4))
    k = j * j * u
    # x = phi + th * sqrt(k)
    # alpha = q/2 + (c/(2j)) * sqrt(k)   since c sqrt(u)/2 = (c/(2j)) * j sqrt(u)
    phi, th = F(0), F(1)
    ap, at = F(q, 2), F(c, 2 * j)
    print("q", q, "j", j, "c", c, "u", u, "k", k)
    for i in range(steps):
        # x - alpha = (phi-ap) + (th-at) sqrt k
        # norm = (phi-ap)^2 - (th-at)^2 * k
        N = (phi - ap) ** 2 - (th - at) ** 2 * k
        print(" i", i, "N", N, "phi", phi, "th", th)
        dlt = phi.denominator * th.denominator // gcd(phi.denominator, th.denominator)
        n1, n2 = int(phi * dlt), int(th * dlt)
        w = (n1 + isqrt(n2 * n2 * k)) // dlt
        def ge(t):
            rhs = t - phi
            return True if rhs <= 0 else th * th * k >= rhs * rhs
        if not ge(w):
            w -= 1
        while ge(w + 1):
            w += 1
        if w > q:
            print(" escape", w)
            break
        E = th * th * k - (phi - w) ** 2
        phi, th = -w * (phi - w) / E, w * th / E

if __name__ == "__main__":
    run(21, 1, 8)
    run(117, 1, 8)

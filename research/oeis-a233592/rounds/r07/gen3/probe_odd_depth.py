"""Odd-q nonintegral candidates: escape depth when b1 <= q and not good."""
from math import isqrt, gcd
from fractions import Fraction as F

def sq_mul_sf(n):
    c = 1
    u = 1
    m = n
    p = 2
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

def depth(k, q, steps=12):
    phi, th = F(0), F(1)
    digits = []
    for i in range(steps):
        d = phi.denominator * th.denominator // gcd(phi.denominator, th.denominator)
        n1 = int(phi * d)
        n2 = int(th * d)
        s = isqrt(n2 * n2 * k)
        w = (n1 + s) // d
        # exact bump
        def ge(t):
            # phi + th sqrt k >= t
            # th sqrt k >= t - phi
            rhs = t - phi
            if rhs <= 0:
                return True
            return th * th * k >= rhs * rhs
        if not ge(w):
            w -= 1
        while ge(w + 1):
            w += 1
        digits.append(w)
        if w > q:
            return i, digits
        # fixed point x^2 = w(x+1)
        if 2 * phi == w and phi * phi + th * th * k == w * (phi + 1):
            return "hit", digits
        E = th * th * k - (phi - w) ** 2
        if E == 0:
            return "E0", digits
        phi, th = -w * (phi - w) / E, w * th / E
    return "deep", digits

def main(qmax=400):
    from collections import Counter
    ctr = Counter()
    deep = []
    hits = []
    for q in range(3, qmax, 2):
        c, u = sq_mul_sf(q * (q + 4))
        if u == 1 or c * c * u != q * (q + 4):
            continue
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            k = j * j * u
            a = isqrt(k)
            if a * a == k:
                continue
            g = k - a * a
            # quick b0
            if a > q:
                ctr["b0>q"] += 1
                continue
            kind, digs = depth(k, q, 10)
            if kind == "hit":
                hits.append((q, j, k, digs))
            elif kind == "deep":
                deep.append((q, j, c, k, digs))
                ctr["deep"] += 1
            else:
                ctr[kind] += 1
    print(dict(ctr))
    print("hits", hits[:6])
    print("deep", deep[:8])

if __name__ == "__main__":
    main()

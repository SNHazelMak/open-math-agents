"""Find the deepest odd-q non-hit survivors for q<600 and record w/j."""
from math import isqrt, gcd
from fractions import Fraction as F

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

def digits_until(k, q, steps=14):
    phi, th = F(0), F(1)
    digs = []
    for i in range(steps):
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
        digs.append(w)
        if w > q:
            return digs
        if 2 * phi == w and phi * phi + th * th * k == w * (phi + 1):
            return ("hit", digs)
        E = th * th * k - (phi - w) ** 2
        phi, th = -w * (phi - w) / E, w * th / E
    return ("deep", digs)

def main():
    best = []
    for q in range(3, 500, 2):
        c, u = sq_mul_sf(q * (q + 4))
        if u == 1 or c * c * u != q * (q + 4):
            continue
        for j in range(1, min(c, 40)):
            if (j * q) % c == 0:
                continue
            k = j * j * u
            a = isqrt(k)
            if a * a >= k:
                continue
            # w = j(q+2) - c*a
            w = j * (q + 2) - c * a
            out = digits_until(k, q, 12)
            if isinstance(out, tuple):
                kind, digs = out
                depth = 99
            else:
                kind, digs, depth = "esc", out, len(out) - 1
            if depth >= 6:
                best.append((depth, q, j, c, u, k, a, w, F(w, j), digs[:8]))
    best.sort(reverse=True)
    print("deepish", len(best))
    for row in best[:12]:
        print(row)

if __name__ == "__main__":
    main()

"""Odd q: if b1 <= q, is the radicand always good (g | 2 a^2)?"""
from math import isqrt, gcd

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

def main(qmax=3000):
    bad = []
    good_low = 0
    escape = 0
    n = 0
    for q in range(3, qmax, 2):
        c, u = sq_mul_sf(q * (q + 4))
        if c * c * u != q * (q + 4) or u == 1:
            continue
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            n += 1
            k = j * j * u
            a = isqrt(k)
            if a * a == k:
                continue
            g = k - a * a
            # x1 = a/(sqrt(k)-a) = a(sqrt(k)+a)/g
            # floor: (a^2 + a*floor(sqrt k stuff))/g
            # x1 = a^2/g + (a/g) sqrt(k)
            # floor of (a^2 + a*sqrt(k))/g
            # = (a^2 + a*a_floor_extra)/g
            s = isqrt(a * a * k)  # floor(a sqrt k)
            # but a*sqrt(k) may need exact floor: floor(a sqrt k)=a*floor(sqrt k) only if no carry. NO.
            # floor( (a^2 + a sqrt k)/g ). Let num = a^2 * den_clear.
            # Use integer: floor( (a * (a + sqrt(k))) / g ) = floor( a^2/g + a sqrt(k)/g )
            # = (a*a*g_inv). Better: x1 = a^2/g + (a/g)sqrt(k), common den g:
            # floor( (a^2 + a sqrt(k)) / g ). floor(a sqrt k) = isqrt(a*a*k).
            num_floor = a * a + isqrt(a * a * k)
            # This is floor(a^2 + a sqrt k), then divide by g. Not the same as floor of quotient if we add first.
            # floor((A+B)/g) where B=a sqrt k, floor(A+B)=A+floor(B) since A integer.
            # floor((A+B)/g) = (A+floor(B))/g if g divides? No, floor(N/g) with N=A+floor(B), but A+B = N + frac, so floor((A+B)/g)=floor( (N+frac)/g ). If frac>0, could bump.
            # Exact method: floor( (a^2 + a sqrt k)/g ) = floor( a (a+sqrt k)/g ).
            # Let S = a*a*k. We need floor( (a*a*g_wait) ).
            # (a^2 + a sqrt k) / g < (q+1) test etc.
            # floor( (a^2 + sqrt(a^2 * k)) / g ) is NOT exact.
            # Write a sqrt k = isqrt(a^2 k) + frac, 0<=frac<1.
            # (a^2 + a sqrt k)/g = (a^2 + isqrt(a^2 k))/g + frac/g.
            # floor = (a^2+isqrt)/g   or +1 if fractional part of that plus frac/g >= 1.
            # Compare (a^2 + a sqrt k) >= g*(w+1) iff (a^2 + a sqrt k)^2 >= g^2 (w+1)^2.
            w = (a * a + isqrt(a * a * k)) // g
            # verify by squaring
            def below(t):
                # a^2 + a sqrt k < t*g ?
                # a sqrt k < t*g - a^2
                rhs = t * g - a * a
                if rhs <= 0:
                    return False
                return a * a * k < rhs * rhs
            while not below(w + 1):
                w += 1
            while w > 0 and below(w):
                w -= 1
            if w > q:
                escape += 1
            else:
                if (2 * a * a) % g == 0:
                    good_low += 1
                else:
                    bad.append((q, j, c, u, k, a, g, w))
                    if len(bad) > 8:
                        print("too many", bad[:8])
                        return
    print("qmax", qmax, "cands", n, "escape", escape, "good_low", good_low, "bad", len(bad))
    print("bad samples", bad[:6])

if __name__ == "__main__":
    main(1500)

from math import isqrt, gcd

def factor(n):
    n = abs(n)
    out = []
    p = 2
    while p * p <= n and p < 10**6:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            out.append((p, e))
        p += 1 if p == 2 else 2
    if n > 1:
        out.append((n, 1))
    return out

for t in (17, 18, 23, 29, 46):
    j = 2 * t + 2
    m = isqrt(2 * j * j)
    C = 9 * (3 * t + 1)**2 * m * m - 8 * (9 * t * t + 9 * t + 1)**2
    num_core = 432 * t**5 * (9 * t * t + 9 * t + 1) * (3 * t + 1)
    g = gcd(C, num_core)
    print("t", t, "m", m, "C", C, "cof", C // g, "factors", factor(C // g))

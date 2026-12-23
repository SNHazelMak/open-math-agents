# Factor the obstruction D = p^2 m^2 - u ga4^2 z^2 for L=5 defect candidates.
from math import isqrt, gcd

def factor(n):
    n = abs(n)
    out = []
    p = 2
    while p * p <= n:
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

rows = []
for b1 in range(1, 41):
    for b2 in range(b1, 41):
        for b3 in range(b2, 41):
            p = b1 * b2 * b3
            Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
            al4 = p + Nu
            ga4 = b1 * (b2 * b3 + b2 + b3)
            g = gcd(p, Nu)
            p1 = p // g
            N1 = Nu // g
            R = p1 + N1
            for u in (2, 3, 5, 6, 7):
                # f = t0*N1, f^2*u < 9
                t0 = 1
                while t0 * t0 * N1 * N1 * u < 9:
                    f = t0 * N1
                    j = t0 * R
                    z = t0 * p1
                    if j * j * u >= b1 * b1:
                        t0 += 1
                        continue
                    m = isqrt(j * j * u)
                    dr = j * j * u - m * m
                    D = p * p * m * m - u * ga4 * ga4 * z * z
                    N = 2 * u * ga4 * p * z * z
                    if D <= 0:
                        t0 += 1
                        continue
                    gnd = gcd(N, D)
                    cof = D // gnd
                    rows.append((cof, u, b1, b2, b3, j, z, f, dr, D, N // D if N % D == 0 else None))
                    t0 += 1

print("positive D", len(rows))
from collections import Counter
c = Counter(r[0] for r in rows)
print("cofactor histogram (D/gcd(N,D))", c.most_common(15))
# show a few with small cofactor
for r in rows:
    if r[0] <= 20:
        print("small cof", r)

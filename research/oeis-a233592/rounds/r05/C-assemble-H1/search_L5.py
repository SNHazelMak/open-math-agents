# Direct L=5 distinguished (ii) test.
# For each ordered prefix, the defect decomposition forces j, z.
# The radicand equation then forces A, hence b4, with no search over b4.
# Run: py -X utf8 search_L5.py
from math import isqrt, gcd

US = (2, 3, 5, 6, 7)

def legendre(a, p):
    return pow(a % p, (p - 1) // 2, p)

def Bu(u, H):
    # product of ell^{v_ell(H)} for odd primes ell|H with ell|u or -u nonsquare mod ell
    n = H
    out = 1
    while n % 2 == 0:
        n //= 2
    p = 3
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            if u % p == 0 or legendre((-u) % p, p) != 1:
                out *= p ** e
        p += 2
    if n > 1 and (u % n == 0 or legendre((-u) % n, n) != 1):
        out *= n
    return out

def f_max(u):
    # largest integer f with f < 3/sqrt(u)
    # f^2 * u < 9
    best = 0
    for f in range(1, 4):
        if f * f * u < 9:
            best = f
    return best

hits = []
prefixes = 0
forced = 0
den_pos = 0
modes = {"den_nonpos": 0, "not_div": 0, "A_le_extra": 0, "b4_not_int": 0, "b4_small": 0, "hit": 0}
samples = []
for b1 in range(1, 61):
    for b2 in range(b1, 61):
        for b3 in range(b2, 61):
            prefixes += 1
            p = b1 * b2 * b3
            Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
            al3 = b1 * b2 + b1 + b2
            al4 = p + Nu
            ga3 = b1 * (b2 + 1)
            ga4 = b1 * (b2 * b3 + b2 + b3)
            g = gcd(p, Nu)
            p1 = p // g
            N1 = Nu // g
            R = p1 + N1
            for u in US:
                fm = f_max(u)
                # f = t0 * N1 < 3/sqrt(u), t0 >= 1
                t0 = 1
                while t0 * N1 <= fm:
                    f = t0 * N1
                    j = t0 * R
                    z = t0 * p1
                    if j * j * u >= b1 * b1:
                        t0 += 1
                        continue
                    # B_u filter is recorded but not used to drop candidates, so a bug there cannot hide a hit.
                    bu = Bu(u, j)
                    m = isqrt(j * j * u)
                    # strict: j*sqrt(u) is irrational, so m < j*sqrt(u), and b1 >= m+1
                    # already j^2 u < b1^2 so m <= b1-1
                    if m < 1 or b1 < m + 1:
                        t0 += 1
                        continue
                    forced += 1
                    # A = 2*u*ga4*p*z^2 / (p^2*m^2 - u*ga4^2*z^2)
                    num = 2 * u * ga4 * p * z * z
                    den = p * p * m * m - u * ga4 * ga4 * z * z
                    if den <= 0:
                        modes["den_nonpos"] += 1
                        t0 += 1
                        continue
                    den_pos += 1
                    if num % den != 0:
                        modes["not_div"] += 1
                        if len(samples) < 8:
                            samples.append(("not_div", u, b1, b2, b3, j, z, f, num, den))
                        t0 += 1
                        continue
                    A = num // den
                    extra = b3 * al3
                    if A <= extra:
                        modes["A_le_extra"] += 1
                        t0 += 1
                        continue
                    if (A - extra) % al4 != 0:
                        modes["b4_not_int"] += 1
                        if len(samples) < 12:
                            samples.append(("b4", u, b1, b2, b3, j, A, extra, al4, (A - extra) % al4))
                        t0 += 1
                        continue
                    b4 = (A - extra) // al4
                    if b4 < b3:
                        modes["b4_small"] += 1
                        t0 += 1
                        continue
                    modes["hit"] += 1
                    hits.append((u, b1, b2, b3, b4, j, z, f, m, A))
                    t0 += 1

print("prefixes", prefixes, "forced", forced, "den>0", den_pos, "hits", len(hits))
print("modes", modes)
for s in samples:
    print(s)

# Also record how often den > 0 among forced pairs, and the gap
# Recompute a few statistics: max of (sqrt(u)*ga4*z/p) / m  to see which side the inequality falls

"""Independent re-check (no early stop) of the C8 certificate on a sub-range:
all odd-L ranges of C8, and even L for a < A_MAX at n = 9..19. Tests z = H*T/P(I) integral."""
from math import isqrt, gcd
import sys


def digits(k, count):
    X, Y, D = 0, 1, 1
    out = []
    for _ in range(count):
        b = (X + isqrt(k * Y * Y)) // D
        out.append(b)
        R = X - b * D
        X, Y, D = -b * D * R, b * D * Y, k * Y * Y - R * R
        g = gcd(gcd(X, Y), D)
        X, Y, D = X // g, Y // g, D // g
    return out


def P_of(I):
    # (1,1) prod M(d) (1,0)^t via r_t recursion P_t = d_t P_{t-1} + d_{t-1} P_{t-2}
    Pm2, Pm1 = 1, I[0] + 1
    for t in range(1, len(I)):
        Pm2, Pm1 = Pm1, I[t] * Pm1 + I[t-1] * Pm2
    return Pm1


def squarefree(u):
    return all(u % (p*p) for p in range(2, isqrt(u) + 1))


hits = odd = even = 0
for u in range(2, 400):
    if not squarefree(u):
        continue
    for j in range(1, 1000):
        k = u * j * j
        if k >= 10**6:
            break
        a = isqrt(k)
        if 2*a*a % (k - a*a) == 0:
            continue
        ns = [n for n in range(5, 20, 2) if u < n*n and (n == 5 or k < 200**2)]
        if not ns:
            continue
        odd += 1
        dg = digits(k, 1 + max(ns))
        for n in ns:
            I = dg[1:1+n]
            T = 1
            for x in I:
                T *= x
            if (j * T) % P_of(I) == 0:
                hits += 1; print("odd hit", k, n)
A_MAX = int(sys.argv[1])
for a in range(2, A_MAX):
    for k in range(a*a + 1, (a+1)**2):
        if 2*a*a % (k - a*a) == 0:
            continue
        even += 1
        dg = digits(k, 2 + 19)
        for n in range(9, 20, 2):
            I = dg[2:2+n]
            T = 1
            for x in I:
                T *= x
            if (a * T) % P_of(I) == 0:
                hits += 1; print("even hit", k, n)
print("odd radicands", odd, "even radicands", even, "hits", hits)

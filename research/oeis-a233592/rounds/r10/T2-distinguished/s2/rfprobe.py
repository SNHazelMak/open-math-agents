# Exploratory: on genuine orbits, does a small reduced norm R=|N^2-k h^2| (R<=4k) ever coexist with defect f>=1?
from math import gcd, isqrt
from fractions import Fraction as Fr
import sys
def blazys(k, M):
    X, Y, Z = 0, 1, 1
    out = []
    for _ in range(M):
        b = (X + isqrt(k*Y*Y)) // Z
        out.append(b)
        v = X - b*Z
        X, Y, Z = -b*Z*v, b*Z*Y, k*Y*Y - v*v
        c = gcd(gcd(X, Y), Z); X//=c; Y//=c; Z//=c
    return out
def split(k):
    u, H, m, p = 1, 1, k, 2
    while p*p <= m:
        e = 0
        while m % p == 0: m//=p; e+=1
        H *= p**(e//2)
        if e % 2: u *= p
        p += 1
    return u*m, H
A1 = int(sys.argv[1]); M = int(sys.argv[2])
best = {}
cnt = {}
for a in range(2, A1+1):
    for gap in range(1, 2*a+1):
        if (2*a*a) % gap == 0: continue
        k = a*a+gap
        u, H = split(k)
        w = blazys(k, M)
        A, B, C, D = 1, 0, 0, 1
        pi = 1
        for i, b in enumerate(w):
            A, B, C, D = A*b+B, A*b, C*b+D, C*b
            pi *= b
            n = i+1   # prefix length = L-1
            L = n+1
            if L < 5: continue
            g = gcd(A, C); N, h = A//g, C//g
            R = N*N - k*h*h
            if L % 2 == 0:
                R = -R
                zq = Fr(pi, C)          # z = pi'/C'
                f = a - zq
            else:
                zq = Fr(H*pi, A)        # z = H pi'/A'
                f = H - zq
            if 0 < R <= 4*k:
                cnt[L] = cnt.get(L, 0)+1
                if L not in best or f > best[L][0]:
                    best[L] = (f, k, w[:n], R)
print('counts of R<=4k by L', sorted(cnt.items()))
for L in sorted(best):
    f, k, ww, R = best[L]
    print('L', L, 'max f %.6f' % float(f), 'k', k, 'R', R, 'prefix', ww)

"""Genuine orbits: how often does the reduced Blazys convergent N/h = A_{L-1}/C_{L-1} satisfy the
whole Pell-side (global) part of the distinguished conditions, i.e.
   even L: R = k h^2 - N^2 > 0,  R | 4 gcd(k, N^2)   (=> q = 4N^2/R, q+4 = 4kh^2/R integers, h^2 | q+4)
   odd  L: R = N^2 - k h^2 > 0,  R | 4 gcd(k, N^2)   (=> q = 4kh^2/R, q+4 = 4N^2/R integers, h^2 | q)
and what then fails (z = pi'/C' resp. H pi'/A' integral?).
Usage: py -X utf8 -B pellside.py AMAX M [AMIN]
"""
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
A1 = int(sys.argv[1]); M = int(sys.argv[2]); A0 = int(sys.argv[3]) if len(sys.argv) > 3 else 2
cnt = {}; zint = {}; ex = {}; fmax = {}; fmin = {}; sc = {}; sfmax = {}
for a in range(A0, A1+1):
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
            L = i+2
            if L < 5: continue
            g = gcd(A, C); N, h = A//g, C//g
            R = (k*h*h - N*N) if L % 2 == 0 else (N*N - k*h*h)
            if R > 0 and (4*gcd(k, N*N)) % R == 0:
                cnt[L] = cnt.get(L, 0) + 1
                z = Fr(pi, C) if L % 2 == 0 else Fr(H*pi, A)
                strict = all(w[m] < w[m+1] for m in range(1, L-2))
                if strict: sc[L] = sc.get(L, 0) + 1; sfmax[L] = max(sfmax.get(L, (-1,)), (fdef_ := ((a - z) if L % 2 == 0 else (H - z)), k, w[:L-1]))
                fdef = (a - z) if L % 2 == 0 else (H - z)
                if L not in fmax or fdef > fmax[L][0]: fmax[L] = (fdef, k, w[:L-1])
                if L not in fmin or fdef < fmin[L][0]: fmin[L] = (fdef, k, w[:L-1])
                if z.denominator == 1:
                    zint[L] = zint.get(L, 0) + 1
                ex.setdefault(L, []).append((k, w[:L-1], R, float(z), w[L-1] if L-1 < len(w) else None))
print('Pell-side satisfied, by L:', sorted(cnt.items()), ' with z integral:', sorted(zint.items()))
print('strictly increasing from w_1:', sorted(sc.items()))
for L in sorted(sfmax): print('strict L', L, 'max defect %.6f' % float(sfmax[L][0]), sfmax[L][1], sfmax[L][2])
for L in sorted(fmax): print('L', L, 'defect f range [%.6f, %.6f]' % (float(fmin[L][0]), float(fmax[L][0])), 'argmax k', fmax[L][1], fmax[L][2])
for L in sorted(ex):
    for x in ex[L][:4]:
        print('L', L, 'k', x[0], 'prefix', x[1], 'R', x[2], 'z~%.4f' % x[3], 'next digit', x[4])

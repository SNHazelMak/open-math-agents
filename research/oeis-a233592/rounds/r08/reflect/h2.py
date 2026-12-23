"""H2: lcm(d_{i-1}, d_i) > h_i for i>=5 on nongood integer-radicand orbits.
Usage: py h2.py kmax imax
"""
import sys
from math import gcd, isqrt
from fractions import Fraction as F

def lcm(a, b): return a*b//gcd(a, b)

def digits(k, n):
    # x = (p + s sqrt k)/d
    p, s, d = 0, 1, 1
    out = []
    for _ in range(n):
        t = isqrt(s*s*k)
        b = (p+t)//d if s > 0 else (p-t-1)//d
        out.append(b)
        pp = p-b*d
        P, S, D = b*d*pp, -b*d*s, pp*pp-s*s*k
        g = gcd(gcd(P, S), D)
        if D < 0: g = -g
        p, s, d = P//g, S//g, D//g
    return out

kmax = int(sys.argv[1]); imax = int(sys.argv[2])
viol = []; best = {}
for k in range(2, kmax+1):
    a = isqrt(k)
    if a*a == k: continue
    g = k-a*a
    if (2*a*a) % g == 0: continue  # good
    bs = digits(k, imax)
    A, B, C, D = 1, 0, 0, 1
    dl = []
    for i in range(imax+1):
        N = abs(A*A-k*C*C)
        di = N//gcd(N, 4*A*A)
        P = abs(A*D-B*C)
        hi = P//gcd(P, A*D+B*C)
        if i >= 4:
            L = lcm(dl[-1], di)
            r = F(L, hi)
            if i not in best or r < best[i][0]: best[i] = (r, k)
            if i >= 5 and L <= hi: viol.append((k, i, dl[-1], di, hi))
        dl.append(di)
        if i < imax:
            b = bs[i]
            A, B, C, D = A*b+B, A*b, C*b+D, C*b
print('viol', len(viol), viol[:10])
for i in sorted(best): print(i, best[i])

"""H1: finite Engel division of jq/c (odd length) and j(q+4)/c (even length); test m > 2(a+1)h.
Usage: py h1.py qmax
"""
import sys
from math import gcd, isqrt
from fractions import Fraction as F
import sympy

def expand(p, h):
    P, H = p, h
    m = 1; E = 1; ds = []
    while True:
        b = P//H
        e = gcd(P, b)
        ds.append(b)
        m *= b//e; E *= e
        if P-b*H == 0: break
        P, H = b*H//e, (P-b*H)//e
        g = gcd(P, H); assert g == 1
    return ds, m, E

qmax = int(sys.argv[1])
cnt = {1: 0, 0: 0}; viol = []; best = {1: None, 0: None}
for q in range(1, qmax+1):
    f = sympy.factorint(q*(q+4))
    c = 1
    for pr, e in f.items(): c *= pr**(e//2)
    u = q*(q+4)//(c*c)
    for j in range(1, c):
        if (j*q) % c == 0: continue
        k = j*j*u; a = isqrt(k)
        if a*a == k: continue
        if (2*a*a) % (k-a*a) == 0: continue
        for par, num in ((1, j*q), (0, j*(q+4))):
            g = gcd(num, c); p, h = num//g, c//g
            ds, m, E = expand(p, h)
            i = len(ds)
            if i < 5 or i % 2 != par or ds[0] != a: continue
            if par == 1 and E % h: continue
            if par == 0 and (j*E) % p: continue
            cnt[par] += 1
            r = F(m, 2*(a+1)*h)
            if best[par] is None or r < best[par][0]: best[par] = (r, q, j, ds)
            if m <= 2*(a+1)*h: viol.append((q, j, par, ds, m, h, a))
print('qmax', qmax, 'odd-ray cases', cnt[1], 'even-ray cases', cnt[0], 'viol', len(viol), viol[:5])
print('best odd', best[1]); print('best even', best[0])

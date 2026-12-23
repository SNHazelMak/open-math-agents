"""Exhaustive distinguished-branch search with b_1..b_{L-3} <= B and b_{L-2}, b_{L-1} UNBOUNDED,
using the proved bounds of report.md (claims C5/C6).  Exact integer arithmetic only.

usage: py -X utf8 family_search.py L B
"""
import sys
from math import gcd, isqrt
from fractions import Fraction as F

def conts(word):
    al = [1, 1]; ga = [0, 1]; bs = [1] + list(word)
    for j in range(2, len(word) + 2):
        al.append(bs[j-1]*al[j-1] + bs[j-2]*al[j-2]); ga.append(bs[j-1]*ga[j-1] + bs[j-2]*ga[j-2])
    return al, ga

def min_m(den):
    # least m >= 1 with den | m^2
    m = 1; n = den; f = 2
    while f*f <= n:
        e = 0
        while n % f == 0: n //= f; e += 1
        m *= f**((e+1)//2); f += 1
    if n > 1: m *= n
    return m

WORDS = []
def search(L, B):
    stats = dict(prefix3=0, pi=0, pi_alive=0, words=0, ii=0)
    hits = []
    def rec(pre):
        if len(pre) == L - 3:
            stats['prefix3'] += 1
            do_last2(pre)
            return
        lo = pre[-1] if pre else 1
        for x in range(lo, B + 1): rec(pre + [x])

    def do_last2(pre):
        b1 = pre[0]
        al, ga = conts(pre)          # al[j], ga[j] for j <= L-2
        P3 = 1
        for x in pre: P3 *= x        # P_{L-3}
        bL3 = pre[-1]                # b_{L-3}
        aL3, gL3 = al[L-3], ga[L-3]
        aL2, gL2 = al[L-2], ga[L-2]
        if L % 2 == 1:
            K = bL3*aL3*P3
            lim = 2*P3*K*K*b1*b1     # b_{L-2}^2 * al_{L-2} ga_{L-2} < lim
            ok2 = lambda b: b*b*aL2*gL2 < lim
        else:
            lim = b1*P3*P3*bL3*gL3   # b_{L-2} ga_{L-2} < lim
            ok2 = lambda b: b*gL2 < lim
        b = bL3
        while ok2(b):
            do_last(pre, b, al, ga)
            b += 1

    def do_last(pre, bL2, al, ga):
        stats['pi'] += 1
        b1 = pre[0]
        a1 = bL2*al[L-2] + pre[-1]*al[L-3]   # al_{L-1}
        g1 = bL2*ga[L-2] + pre[-1]*ga[L-3]   # ga_{L-1}
        p = bL2
        for x in pre: p *= x                 # p = P_{L-2}
        ga_ = gcd(a1, p)
        if L % 2 == 0:
            if g1 > b1*gcd(g1, a1)*gcd(g1, p): return      # (E2)
            lim = 2*p*a1*b1*b1                               # b_{L-1} * gam < lim  (E1')
            ok = lambda b: b*g1 < lim
        else:
            lim = 2*p*ga_*ga_*b1*b1                          # b_{L-1} * al' * gam < lim
            ok = lambda b: b*a1*g1 < lim
        if not ok(bL2): return
        stats['pi_alive'] += 1
        # t = 2 b al' gam / p integral  =>  b multiple of step
        step = p // gcd(p, 2*a1*g1)
        b = ((bL2 + step - 1)//step)*step
        while ok(b):
            A = b*a1 + bL2*al[L-2]
            g = b*g1 + bL2*ga[L-2]
            t = 2*b*a1*g1//p
            if L % 2 == 0:
                num = 2*a1*g
            else:
                num = 2*A*g1
            if num % p == 0:
                q = num//p
                if b <= t < q:
                    stats['words'] += 1; WORDS.append((tuple(pre + [bL2, b, t]), q))
                    if L % 2 == 0:
                        rho = F(a1*(a1*g + 2*p), g*g1*g1)
                    else:
                        rho = F(A*a1*a1, g1*(A*g1 + 2*p))
                    den = rho.denominator
                    m0 = min_m(den) if den <= b1*b1 else b1 + 1
                    if m0 <= b1:
                        stats['ii'] += 1; hits.append((pre + [bL2, b, t], q, m0))
            b += step
    rec([])
    return stats, hits

if __name__ == '__main__':
    L = int(sys.argv[1]); B = int(sys.argv[2])
    st, hits = search(L, B)
    print('L', L, 'B', B, st)
    for h in hits[:50]: print('HIT', h)


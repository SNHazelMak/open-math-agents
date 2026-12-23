"""E9: fast relaxed search on the (L odd, n = 2) branch.
For prefix p = (b_1..b_{L-2}) (odd length), T_{L-1} = [[al,be],[ga,de]], N2 = 2 al de/P'' (gap identity), and every
divisor d = q+2 of N2 with d^2 > N2 (i.e. h < q): lambda = d ga/al, rho = q(q+4)/lambda^2.
(ii)-type test without factoring q(q+4): n0 = min{a : a^2 rho in Z} <= b_1  needs den(rho) <= b_1^2.
Records every relaxed hit (n0 <= b_1) and whether r = (P''(q^2+3q+1)-E')/(2 al ga) and t are integral and ordered.
A hit with all conditions satisfied would be a genuine counterexample word (checked by forward computation).
usage: py -X utf8 e9_fast.py prefix_len B b1_lo b1_hi
"""
import sys, time
from math import gcd, isqrt
from fractions import Fraction as F
import sympy
from e2_stats import T_of
from nonunit_sieve import fmerge, divisors_from
from blib import forward

PL = int(sys.argv[1]); BM = int(sys.argv[2]); LO = int(sys.argv[3]); HI = int(sys.argv[4])
t0 = time.time(); ncand = 0; hits = []; full = []
fcache = {}
def fi(n):
    f = fcache.get(n)
    if f is None:
        f = sympy.factorint(n); fcache[n] = f
    return f

def rec(pre):
    global ncand
    if len(pre) == PL:
        al, be, ga, de = T_of(pre)
        P = 1
        for x in pre: P *= x
        X = 2*al*de if PL % 2 else 2*be*ga
        if X % P: return
        N2 = X//P
        fac = fmerge((fi(2), 1), (fi(al), 1), (fi(de), 1)) if PL % 2 else fmerge((fi(2), 1), (fi(be), 1), (fi(ga), 1))
        for p in list(fac):
            e = 0; PP = P
            while PP % p == 0: PP //= p; e += 1
            fac[p] -= e
        assert all(v >= 0 for v in fac.values())
        E1 = be*ga + al*de
        b1 = pre[0]
        for d in divisors_from(fac):
            if d*d <= N2 or d < 4: continue
            ncand += 1
            q = d - 2
            lam = F(d*ga, al) if PL % 2 else F(q*(q+4)*ga, d*al)
            rho = F(q*(q+4))/(lam*lam)
            D = rho.denominator
            if D > b1*b1: continue
            n0 = 1
            for p, e in sympy.factorint(D).items(): n0 *= p**((e+1)//2)
            if n0 > b1: continue
            num = P*(q*q+3*q+1) - E1
            r = F(num, 2*al*ga); t = F(num, P*(q+2))
            ok = r.denominator == 1 and t.denominator == 1 and pre[-1] <= r <= t < q
            rec_ = (tuple(pre), q, n0, str(r), str(t), str(rho))
            hits.append(rec_)
            if ok:
                k = (n0*n0*rho)
                assert k.denominator == 1
                digs, idx = forward(int(k), len(pre)+6)
                full.append(rec_ + (int(k), digs, idx))
        return
    lo = pre[-1] if pre else LO
    hi = HI if not pre else BM
    for x in range(lo, hi+1): rec(pre + [x])

rec([])
print('prefix length %d, b_1 in [%d,%d], digits <= %d: %d divisor candidates, %d relaxed hits, %d FULL hits, %.1fs'
      % (PL, LO, HI, BM, ncand, len(hits), len(full), time.time()-t0))
for h in hits: print('  relaxed', h)
for h in full: print('  FULL', h)


"""E7: relaxed diagnostic on the (L odd, n=2) branch.
lambda = (q+2) ga'/al' and q+2 = d | N2 = 2 al' de'/P''  (gap identity).  Ignore integrality/ordering of r, t
and ask only whether num(lambda/c) <= b_1 ever happens.  Then report which of the dropped conditions kills each
relaxed hit.
usage: py -X utf8 e7_relaxed.py Lm2 B      (Lm2 = L-2 = prefix length, L odd => Lm2 odd)
"""
import sys
from fractions import Fraction as F
import sympy
from blib import sqsplit
from e2_stats import T_of

Lm2 = int(sys.argv[1]); BM = int(sys.argv[2])
hits = []; total = 0
def rec(pre):
    global total
    if len(pre) == Lm2:
        al, be, ga, de = T_of(pre)
        P = 1
        for x in pre: P *= x
        if (2*al*de) % P: return
        N2 = 2*al*de//P
        E1 = be*ga + al*de
        for d in sympy.divisors(N2):
            q = d - 2
            if q < 2: continue
            total += 1
            c, u = sqsplit(q*(q+4))
            n0 = (F(d*ga, al)/c).numerator
            if n0 <= pre[0]:
                num = P*(q*q+3*q+1) - E1
                r = F(num, 2*al*ga); t = F(num, P*(q+2))
                why = []
                if r.denominator != 1: why.append('r not integral')
                if t.denominator != 1: why.append('t not integral')
                if r < pre[-1]: why.append('r < b_{L-2}')
                if r > t: why.append('r > t')
                if t >= q: why.append('t >= q')
                hits.append((pre, q, n0, str(r), str(t), why))
        return
    lo = pre[-1] if pre else 1
    for x in range(lo, BM+1): rec(pre+[x])
rec([])
print('prefix length', Lm2, 'bound', BM, 'divisor candidates', total, 'relaxed hits', len(hits))
for h in hits[:40]: print(' ', h)

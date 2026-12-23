"""E7b: relaxed diagnostic on the n=2 branch, both parities, any prefix length.
L odd : lambda = (q+2) ga'/al',              q+2 | N2 = 2 al' de'/P''
L even: lambda = q(q+4) ga'/((q+2) al'),     q+2 | N2 = 2 be' ga'/P''
r = (P''(q^2+3q+1) - E')/(2 al' ga'),  t = (P''(q^2+3q+1) - E')/(P''(q+2)).
Report relaxed hits num(lambda/c) <= b_1 and which dropped condition fails.
usage: py -X utf8 e7b_relaxed.py Lm2 B [maxprint]
"""
import sys
from fractions import Fraction as F
from collections import Counter
import sympy
from blib import sqsplit
from e2_stats import T_of

Lm2 = int(sys.argv[1]); BM = int(sys.argv[2]); MP = int(sys.argv[3]) if len(sys.argv) > 3 else 30
Lodd = (Lm2 % 2 == 1)
hits = []; total = 0; why_count = Counter()
def rec(pre):
    global total
    if len(pre) == Lm2:
        al, be, ga, de = T_of(pre)
        P = 1
        for x in pre: P *= x
        X = 2*al*de if Lodd else 2*be*ga
        if X % P: return
        N2 = X//P
        E1 = be*ga + al*de
        for d in sympy.divisors(N2):
            q = d - 2
            if q < 2: continue
            total += 1
            c, u = sqsplit(q*(q+4))
            lm = F(d*ga, al) if Lodd else F(q*(q+4)*ga, d*al)
            n0 = (lm/c).numerator
            if n0 <= pre[0]:
                num = P*(q*q+3*q+1) - E1
                r = F(num, 2*al*ga); t = F(num, P*(q+2))
                why = []
                if r.denominator != 1: why.append('r~Z')
                if t.denominator != 1: why.append('t~Z')
                if r < pre[-1]: why.append('r<b')
                if r > t: why.append('r>t')
                if t >= q: why.append('t>=q')
                why_count[tuple(why)] += 1
                hits.append((pre, q, n0, str(r), str(t), why))
        return
    lo = pre[-1] if pre else 1
    for x in range(lo, BM+1): rec(pre+[x])
rec([])
print('L=%d (%s) prefix bound %d: divisor candidates %d, relaxed hits %d' % (Lm2+2, 'odd' if Lodd else 'even', BM, total, len(hits)))
print('failure pattern counts:', dict(why_count))
good = [h for h in hits if not h[5]]
print('FULL HITS (all conditions):', good)
only_r = [h for h in hits if h[5] == ['r~Z']]
print('hits failing only integrality of r: %d' % len(only_r))
for h in only_r[:MP]: print('  ', h)

"""Exact verification of the closed forms used in report.md (all nodes in nodes_*.json).
I1  qFG = (q+4) A C t^2
I2  AG - CF = 2 (-1)^m P_m        (P_m = b_1...b_m, m = L-1)
I3  z^2 = CG/(AF) = C^2 t^2 (q+4) / (q F^2)
I4  x_2 is a root of (v-(2b+1)e) X^2 - 2b(v+e) X - 2bv, rho_2 = 1+e/v, b=b_1; R = b(v-e)/(2v)
I5  distinguished branch (t*P_m = 2BD): t = 2 b_m A_{m-1} C_{m-1}/P_{m-1},
    q = 2 A_m C_{m-1}/P_{m-1} (m odd), 2 A_{m-1} C_m / P_{m-1} (m even),
    z^2 = (C_{m-1}/A_{m-1})^2 ((q+4)/q)^{+1 (m odd), -1 (m even)}
"""
import json, sys, glob
from fractions import Fraction as Fr
from math import prod
from rho2enum import mat, direct_R

def conts(pre):
    A = [1, pre[0]]; C = [1, pre[0] + 1]
    for k in range(2, len(pre) + 1):
        A.append(pre[k-1] * A[-1] + pre[k-2] * A[-2]); C.append(pre[k-1] * C[-1] + pre[k-2] * C[-2])
    return A, C

tot = dist = 0; checked4 = 0
bylen = {}
for fn in sorted(glob.glob('nodes_L*.json')):
    for w, q, Rs in json.load(open(fn)):
        pre, t = w[:-1], w[-1]; m = len(pre)
        A, B, C, D = mat(pre)
        F = t*A + 2*B; G = t*C + 2*D; Pm = prod(pre)
        assert q*F*G == (q+4)*A*C*t*t
        assert A*G - C*F == 2*(-1)**m*Pm
        z2 = Fr(C*G, A*F)
        assert z2 == Fr(C*C*t*t*(q+4), q*F*F)
        R = Fr(Rs); assert 1/(z2-1) == R
        Ak, Ck = conts(pre)
        assert (Ak[m], Ck[m]) == (A, C) and B == pre[-1]*Ak[m-1] and D == pre[-1]*Ck[m-1]
        if m >= 2 and checked4 < 3000:
            b = w[0]
            rho2 = 2 - 2*R/b
            v, e = rho2.denominator, rho2.numerator - rho2.denominator
            assert R == Fr(b*(v-e), 2*v)
            # x_2 = M_{w[1:]}(alpha): compute and test quadratic
            Dq = q*q + 4*q
            x, y = Fr(q, 2), Fr(1, 2)
            for bb in reversed(w[1:]):
                nrm = x*x - y*y*Dq; x, y = bb*(1 + x/nrm), -bb*y/nrm
            a2, a1, a0 = v-(2*b+1)*e, -2*b*(v+e), -2*b*v
            # (x+y s)^2 = x^2+y^2 D + 2xy s
            assert a2*(x*x + y*y*Dq) + a1*x + a0 == 0 and a2*2*x*y + a1*y == 0
            checked4 += 1
        tot += 1
        L = m + 1
        if m >= 2 and t*Pm == 2*B*D:
            dist += 1; bylen[L] = bylen.get(L, 0) + 1
            p = prod(pre[:-1])
            assert t*p == 2*pre[-1]*Ak[m-1]*Ck[m-1]
            if m % 2: assert q*p == 2*Ak[m]*Ck[m-1]; assert z2 == Fr(Ck[m-1], Ak[m-1])**2*Fr(q+4, q)
            else: assert q*p == 2*Ak[m-1]*Ck[m]; assert z2 == Fr(Ck[m-1], Ak[m-1])**2*Fr(q, q+4)
print('nodes', tot, 'I1-I3 ok; I4 checked on', checked4, '; distinguished nodes', dist, 'by L', bylen, '; I5 ok')

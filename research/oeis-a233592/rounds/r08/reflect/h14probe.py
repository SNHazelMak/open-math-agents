"""H14 probe: row denominators H_i of the contact array W_{i,n} on rational terminal chains.
Chain: b_0 = a = b_1, x_1 = rho2 node of word w, tail q. Work in Q(sqrt u) with Fraction coords.
"""
import json, sys
from fractions import Fraction as F
from math import isqrt, lcm
import sympy

def sqf(n):
    s = 1
    for p, e in sympy.factorint(n).items():
        if e % 2: s *= p
    return s

class E2:
    def __init__(s, a, b): s.a = F(a); s.b = F(b)
    def __add__(s, o): return E2(s.a+o.a, s.b+o.b)
    def __mul__(s, o): return E2(s.a*o.a+U*s.b*o.b, s.a*o.b+s.b*o.a)
    def conj(s): return E2(s.a, -s.b)
    def inv(s):
        n = s.a*s.a-U*s.b*s.b
        return E2(s.a/n, -s.b/n)

recs = json.load(open(sys.argv[1]))
tot = 0; rowsH1 = 0; rows = 0; examples = []
for w, q, Xs, Ys, ok in recs[:int(sys.argv[2])]:
    X = F(Xs)
    z2 = 1+1/X
    S2 = q*(q+4); U = sqf(S2); c = isqrt(S2//U)
    a = w[0]
    k = a*a*z2  # rational radicand
    # r = sqrt(k) = rr * sqrt(U)
    rr2 = k/U
    rr = F(isqrt(rr2.numerator), isqrt(rr2.denominator))
    assert rr*rr == rr2
    r = E2(0, rr)
    digs = [a]+w
    Q = q+2
    Eu = E2(F(Q, 2), F(c, 2))
    Ei = Eu.inv()
    Us = [E2(1, 0), E2(a, 0)+r]
    for i in range(1, len(digs)):
        Us.append(E2(digs[i], 0)*Us[i]+E2(digs[i-1], 0)*Us[i-1])
    Ps = [1]
    for b in digs: Ps.append(Ps[-1]*b)
    Hs = []
    for i in range(1, len(digs)+1):
        prod = Us[i]*Us[i-1]
        Ws = []
        for n in (0, 1):
            v = prod if n == 0 else Ei*prod
            # [.]_r : coefficient of r = coefficient of sqrt U divided by rr
            Ws.append(v.b/rr/Ps[i-1])
        H = lcm(Ws[0].denominator, Ws[1].denominator)
        Hs.append(H)
    tot += 1
    rows += len(Hs)-1; rowsH1 += sum(1 for h in Hs[1:] if h == 1)
    if len(examples) < 6: examples.append((w, q, Hs))
print('chains', tot, 'rows i>=2', rows, 'rows with H_i=1', rowsH1)
for e in examples: print(e)

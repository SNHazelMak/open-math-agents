# Clean formulation (B-chain round r01, checkpoint 2)
#  T = J M_{b_1} ... M_{b_{L-1}} = [[al,be],[ga,de]],  J=[[1,1],[1,0]], M_b=[[b,b],[1,0]]
#  b = b_L. K = ga*b+2*de, Lam = al*b+2*be.
#  (i)  <=>  q*K*Lam == al*ga*b^2*(q+4)      (q = 2 al ga b^2 / (E b + 2 be de))
#  (ii) <=>  a0 := qK / gcd(qK, al*b*c) <= b_1,   c = squarepart of q(q+4)
import sys, sympy
from fractions import Fraction as F
from math import gcd

def T_of(prefix):
    al, be, ga, de = 1, 1, 1, 0
    for x in prefix:
        al, be, ga, de = al*x + be, al*x, ga*x + de, ga*x
    return al, be, ga, de

def sqpart(n):
    c = 1
    for p, e in sympy.factorint(n).items(): c *= p ** (e // 2)
    return c

def lastdigits(prefix):
    """all (b,q) with b>=prefix[-1], q>b integer satisfying (i)"""
    al, be, ga, de = T_of(prefix)
    E = al*de + be*ga
    H = 2*al*ga; G0 = 2*be*de
    out = []
    for W in sympy.divisors(H * G0 * G0):
        if W <= G0 or (W - G0) % E: continue
        b = (W - G0) // E
        if b < prefix[-1]: continue
        if (H*b*b) % W: continue
        q = H*b*b // W
        if q <= b: continue
        out.append((b, q))
    return out

def chain_check(word, q):
    D = q*q + 4*q
    def inv(u):
        n = u[0]*u[0] - u[1]*u[1]*D; return (u[0]/n, -u[1]/n)
    r = (F(q, 2), F(1, 2))
    for b in reversed(word):
        ir = inv(r); r = (b*(1 + ir[0]), b*ir[1])
    x, y = r
    return (2*x + 1)**2 - 4*y*y*D == 1, x

def info(word, q):
    prefix, b = word[:-1], word[-1]
    al, be, ga, de = T_of(prefix)
    K = ga*b + 2*de; Lam = al*b + 2*be
    assert q*K*Lam == al*ga*b*b*(q+4)
    c = sqpart(q*(q+4))
    a0 = q*K // gcd(q*K, al*b*c)
    return dict(al=al, be=be, ga=ga, de=de, K=K, Lam=Lam, c=c, a0=a0)

if __name__ == '__main__':
    L = int(sys.argv[1]); BMAX = int(sys.argv[2]); chk = len(sys.argv) > 3
    cnt = 0; bad = 0
    def rec(prefix):
        global cnt, bad
        if len(prefix) == L - 1:
            for b, q in lastdigits(prefix):
                w = prefix + [b]
                if chk:
                    ok, x = chain_check(w, q); assert ok
                d = info(w, q); cnt += 1
                if d['a0'] <= w[0]: bad += 1
                print(q, w, 'a0', d['a0'], 'c', d['c'], 'K', d['K'], 'al', d['al'], 'II' if d['a0'] <= w[0] else '')
            return
        lo = prefix[-1] if prefix else 1
        for x in range(lo, BMAX + 1): rec(prefix + [x])
    rec([])
    print('total', cnt, 'with (ii):', bad)

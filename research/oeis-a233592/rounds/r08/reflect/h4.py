"""H4: classify three-step resets alpha_Q -> alpha_q with digits d<=e<=v<q.
x = M_{d,e,v}(alpha_q) is alpha_Q (rational Q) iff N(x+1)=1; q is then forced (linear).
Usage: py h4.py ecap vcap
"""
import sys
from fractions import Fraction as F
from math import isqrt, gcd

def wm(w):
    A, B, C, D = 1, 0, 0, 1
    for b in w:
        A, B, C, D = A*b+B, A*b, C*b+D, C*b
    return A, B, C, D

def floor_qs(a, b, Dq):
    m = a.denominator*b.denominator//gcd(a.denominator, b.denominator)
    A = int(a*m); B = int(b*m)
    if B == 0: return A//m
    t = isqrt(B*B*Dq)
    return (A+t)//m if B > 0 else (A-t-1)//m

def realword(w, q):
    A, B, C, D = wm(w)
    Dq = q*q+4*q
    n0, n1 = F(A*q, 2)+B, F(A, 2)
    d0, d1 = F(C*q, 2)+D, F(C, 2)
    N = d0*d0-d1*d1*Dq
    X = (n0*d0-n1*d1*Dq)/N; Y = (n1*d0-n0*d1)/N
    x = (X, Y)
    for b in w:
        if floor_qs(x[0], x[1], Dq) != b: return None
        a0 = x[0]-b; a1 = x[1]; NN = a0*a0-a1*a1*Dq
        x = (b*a0/NN, -b*a1/NN)
    assert x == (F(q, 2), F(1, 2))
    return 2*X, Y

ecap = int(sys.argv[1]); vcap = int(sys.argv[2])
tot = 0; canon = 0; noncanon = []; nonreal = 0
for d in range(1, ecap+1):
    for e in range(d, ecap+1):
        for v in range(e, vcap+1):
            A, B, C, D = wm([d, e, v])
            num = D*D-(B+D)**2
            den = (A+C)*(B+D-A-C)+C*C-C*D
            if den == 0 or num % den: continue
            q = num//den
            if q <= v: continue
            r = realword([d, e, v], q)
            if r is None: nonreal += 1; continue
            Q, Y = r
            if Q <= 0 or Q.denominator == 1: continue
            tot += 1
            ok = (v == (d+2)*e and q == v+d and Q == F(d*d*(q+4), (d+1)*q-d*d))
            if ok: canon += 1
            else: noncanon.append((d, e, v, q, Q))
print('resets', tot, 'canonical', canon, 'noncanonical', len(noncanon), 'nonreal skipped', nonreal)
for r in noncanon[:15]: print(' ', r)

"""Enumerate rho=2 nodes (rational terminal words) via fold.tails and test H5,H6,H8,H10,H13.
Word w=(b_1..b_{L-1}, t), x_1 = M_w(alpha_q). Verified directly: Tr(1/x_1) = -2.
Usage: py rho2corpus.py Lprefix cap
"""
import sys, json
from fractions import Fraction as F
from math import gcd, isqrt, prod
from itertools import combinations_with_replacement
import sympy
from fold import tails

def wm(w):
    A, B, C, D = 1, 0, 0, 1
    for b in w:
        A, B, C, D = A*b+B, A*b, C*b+D, C*b
    return A, B, C, D

def sqf(n):
    s = 1
    for p, e in sympy.factorint(n).items():
        if e % 2: s *= p
    return s

def floor_qs(a, b, D):
    # floor(a + b sqrt D), a,b Fractions
    m = a.denominator*b.denominator//gcd(a.denominator, b.denominator)
    A = a*m; B = b*m
    A = int(A); B = int(B)
    if B == 0: return A//m
    t = isqrt(B*B*D)
    return (A+t)//m if B > 0 else (A-t-1)//m

def node(w, q):
    A, B, C, D = wm(w)
    Dq = q*q+4*q
    n0, n1 = F(A*q, 2)+B, F(A, 2)
    d0, d1 = F(C*q, 2)+D, F(C, 2)
    N = d0*d0-d1*d1*Dq
    X = (n0*d0-n1*d1*Dq)/N
    Y = (n1*d0-n0*d1)/N
    # 1/x1 = (d0+d1 S)/(n0+n1 S); trace = 2(d0 n0 - d1 n1 Dq)/(n0^2-n1^2 Dq)
    tr = 2*(d0*n0-d1*n1*Dq)/(n0*n0-n1*n1*Dq)
    assert tr == -2, (w, q, tr)
    assert X*X+X == Y*Y*Dq
    return X, Y, Dq

def digits_ok(X, Y, Dq, w, q):
    x = (X, Y)
    for b in w:
        if floor_qs(x[0], x[1], Dq) != b: return False
        a0 = x[0]-b; a1 = x[1]
        N = a0*a0-a1*a1*Dq
        x = (b*a0/N, -b*a1/N)
    return x == (F(q, 2), F(1, 2))

def minimal_a(n):
    a = 1
    for p, e in sympy.factorint(n).items():
        a *= p**((e+1)//2)
    return a

Lp = int(sys.argv[1]); cap = int(sys.argv[2])
recs = []
for pre in combinations_with_replacement(range(1, cap+1), Lp):
    pre = list(pre)
    for t, r in tails(pre):
        w = pre+[t]; q = r['q']
        X, Y, Dq = node(w, q)
        ok = digits_ok(X, Y, Dq, w, q)
        recs.append((w, q, X, Y, ok))
print('L', Lp+1, 'cap', cap, 'nodes', len(recs), 'digit-consistent', sum(r[4] for r in recs))
v5 = []; v6 = []; v8 = []; v10 = []; v13 = []; ratios = []
for w, q, X, Y, ok in recs:
    b1 = w[0]; n = X.numerator; d = X.denominator
    ratios.append((F(n, b1*b1), tuple(w), q, ok))
    if n <= b1*b1: v5.append((w, q, X, ok))
    # H8: z = sqrt(1+1/R) = (m/n') sqrt u
    z2 = 1+1/X  # = (n+d)/n
    nn, dd = z2.numerator, z2.denominator
    s = sqf(dd)  # z = sqrt(nn/dd) = sqrt(nn*s)/ (sqrt(dd*s))  ; n' = sqrt(dd*s)/gcd stuff
    # z = (m/n') sqrt u with u = sqf(nn*dd); write z^2 = m^2 u / n'^2
    u = sqf(nn*dd)
    m2_over_np2 = z2/u
    np2 = m2_over_np2.denominator; npr = isqrt(np2); assert npr*npr == np2
    if npr <= b1: v8.append((w, q, X, npr, ok))
    # H6
    A, B, C, D = wm(w)
    Delta = 2*A*A+2*A*C-2*A*B-A*D-B*C
    T = B*(2*A-B); Den = 2*A*D+2*B*C-2*B*D+2*C*D-D*D
    assert q*Delta == 2*B*(B+D), (w, q)
    assert F(T, Den) == X, (w, q, F(T, Den), X)
    g = gcd(T, Den)
    if (12*b1*b1*abs(Delta)) % g: v6.append((w, q, g, Delta))
    # H10
    if len(w) >= 3 and 2*X >= 1:
        ps = sympy.factorint(n)
        if not any(p > 2*X for p in ps): v10.append((w, q, X, ok))
    # H13
    if q % 2 == 1 and prod(w) % 2 == 1: v13.append((w, q, ok))
ratios.sort()
print('H5 viol (num(R)<=b1^2):', len(v5), v5[:5])
print('H5 min ratios:', [(str(r[0]), r[1], r[2], r[3]) for r in ratios[:6]])
print('H6 viol (g !| 12 b1^2 Delta):', len(v6), v6[:5])
print('H8 viol (n\'<=b1):', len(v8), v8[:5])
print('H10 viol:', len(v10), v10[:5])
print('odd q nodes:', sum(1 for r in recs if r[1] % 2), 'H13 viol (q odd, P odd):', len(v13), v13[:5])
json.dump([(r[0], r[1], str(r[2]), str(r[3]), r[4]) for r in recs], open(f'rho2_L{Lp+1}_{cap}.json', 'w'))

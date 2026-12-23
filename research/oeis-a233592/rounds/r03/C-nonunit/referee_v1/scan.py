"""Referee: independent unordered L=4 scan (C7) and search for (i)-solutions whose eta is an algebraic
integer (integral trace) but not in Z[w] (C1 consequence 3)."""
import sys, itertools
from fractions import Fraction as F
from math import gcd
import sympy

def Tm(prefix):
    al, be, ga, de = 1, 1, 1, 0
    for x in prefix:
        al, be, ga, de = al*x + be, al*x, ga*x + de, ga*x
    return al, be, ga, de

def divisors(n):
    ds = [1]
    for p, e in sympy.factorint(n).items():
        ds = [d * p**k for d in ds for k in range(e+1)]
    return ds

def sols(prefix):
    al, be, ga, de = Tm(prefix)
    E = al*de + be*ga; G = 2*be*de; H = 2*al*ga
    out = []
    for W in divisors(H*G*G):
        if W <= G or (W - G) % E: continue
        b = (W - G)//E
        if (H*b*b) % W: continue
        q = H*b*b//W
        if q > b: out.append((b, q))
    return out

def cu(n):
    c = 1
    for p, e in sympy.factorint(n).items(): c *= p**(e//2)
    return c

def analyse(prefix, b, q):
    al, be, ga, de = Tm(prefix)
    P = 1
    for x in prefix: P *= x
    E = al*de + be*ga
    th = F(2*be*de, b)
    Y = th/P; X = (E - q*th)/P
    assert X*X + q*X*Y - q*Y*Y == 1
    tr = 2*X + q*Y
    c = cu(q*(q+4)); K = ga*b + 2*de
    a0 = F(al*b*c, q*K).denominator
    return X, Y, tr, a0

mode = sys.argv[1]
if mode == 'c7':
    tot = units = 0; nonu = []
    for pre in itertools.product(range(1, 9), repeat=3):
        if pre[0] <= pre[1] <= pre[2]: continue
        for b, q in sols(list(pre)):
            tot += 1
            X, Y, tr, a0 = analyse(list(pre), b, q)
            if X.denominator == 1 and Y.denominator == 1: units += 1
            else: nonu.append((pre, b, q, X, Y, tr, a0))
    print('total', tot, 'units', units, 'nonunits', nonu)
else:
    L = int(sys.argv[2]); B = int(sys.argv[3])
    cnt = 0; nonu = 0; algint = []
    for pre in itertools.product(range(1, B+1), repeat=L-1):
        for b, q in sols(list(pre)):
            cnt += 1
            X, Y, tr, a0 = analyse(list(pre), b, q)
            if X.denominator != 1 or Y.denominator != 1:
                nonu += 1
                ordered = all(pre[i] <= pre[i+1] for i in range(L-2)) and pre[-1] <= b
                if tr.denominator == 1: algint.append((pre, b, q, X, Y, ordered))
                elif ordered: print('ORDERED NONUNIT', pre, b, q, X, Y, tr)
    print('L', L, 'B', B, 'solutions', cnt, 'nonunits', nonu, 'alg-int nonunits', len(algint))
    for r in algint[:10]: print('  ', r)

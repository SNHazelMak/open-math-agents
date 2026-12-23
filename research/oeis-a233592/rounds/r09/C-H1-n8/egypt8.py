"""Exhaustive enumeration of length-8 distinguished Egyptian data.

Inner word I=(d1..d5), a<=d1<=...<=d5, z=a-f, f in 1..4, with
    a/z = P(I)/prod(I)
(P = path continuant).  For every such I and every B in [a,d1] we build
M7 = M(a)M(B)M(d1)...M(d5), M(b)=[[b,b],[1,0]], and test the exact
completion conditions (sigma | 2zn, sigma = e' mod g0, sigma >= g0*d5+e',
h^2 | n*sigma+2z, t,q integral, k integral).
Usage: py -X utf8 egypt8.py AMAX [AMIN]
"""
from fractions import Fraction as Fr
from math import gcd, prod
from sys import argv
from sympy import factorint, divisors
import json

def cont(ws):
    # path continuant P(ws)/prod(ws) as Fraction: sum over independent sets
    R_prev, R = Fr(1), Fr(1)  # R_{-1}, R_0
    for i, d in enumerate(ws):
        if i == 0:
            R_prev, R = R, R + Fr(1, d)
        else:
            R_prev, R = R, R + R_prev / d
    return R

def matrix(word):
    A, B, C, D = 1, 0, 0, 1
    for b in word:
        A, B, C, D = A*b+B, A*b, C*b+D, C*b
    return A, B, C, D

def mergef(*ns):
    F = {}
    for n in ns:
        for p, e in factorint(n).items():
            F[p] = F.get(p, 0)+e
    return F

def divs_from(F):
    ds = [1]
    for p, e in F.items():
        ds = [d*p**i for d in ds for i in range(e+1)]
    return ds

FMIN = 1
def egypt(a):
    sols = []
    for f in range(FMIN, min(4, a-1)+1):
        z = a-f
        T = Fr(a, z)
        d1 = a
        while cont([d1]*5) >= T:
            if cont([d1]) < T:
                d2 = d1
                while cont([d1]+[d2]*4) >= T:
                    if cont([d1, d2]) < T:
                        d3 = d2
                        while cont([d1, d2]+[d3]*3) >= T:
                            R3 = cont([d1, d2, d3])
                            if R3 < T:
                                al = cont([d1, d2])
                                be = R3
                                r = T-R3
                                rn, rd = r.numerator, r.denominator
                                an, ad = al.numerator, al.denominator
                                bn, bd = be.numerator, be.denominator
                                F = mergef(rd, rd, an, bn)
                                N = rd*rd*an*bn
                                for X4 in divs_from(F):
                                    num = X4+an*rd
                                    if num % (rn*ad):
                                        continue
                                    d4 = num//(rn*ad)
                                    if d4 < d3:
                                        continue
                                    X5 = N//X4
                                    num5 = X5+bn*rd
                                    if num5 % (rn*bd):
                                        continue
                                    d5 = num5//(rn*bd)
                                    if d5 < d4:
                                        continue
                                    I = (d1, d2, d3, d4, d5)
                                    assert cont(I) == T
                                    sols.append((a, z, I))
                            d3 += 1
                    d2 += 1
            d1 += 1
    return sols

def complete(a, z, I, B):
    word = (a, B)+I
    A7, B7, C7, D7 = matrix(word)
    g0 = gcd(A7, C7)
    n, h = A7//g0, C7//g0
    assert (B7*C7-A7*D7) == z*C7
    assert D7 % h == 0
    e = D7//h
    d5 = I[-1]
    res = []
    for sig in divisors(2*z*n):
        if sig < g0*d5+e or (sig-e) % g0:
            continue
        if (n*sig+2*z) % (h*h):
            continue
        s = (sig-e)//g0
        if (2*n*g0*s) % z or (2*n*sig) % z:
            continue
        num = n*(n*sig+2*z)
        if num % (sig*h*h):
            continue
        res.append((sig, s))
    return dict(g0=g0, n=n, h=h, e=e, res=res)

if __name__ == '__main__':
    amax = int(argv[1]); amin = int(argv[2]) if len(argv) > 2 else 2
    FMIN = int(argv[3]) if len(argv) > 3 else 1
    OUT = argv[4] if len(argv) > 4 else 'egypt8_out.json'
    tot = 0; hits = []
    out = []
    for a in range(amin, amax+1):
        S = egypt(a)
        tot += len(S)
        for (a_, z, I) in S:
            for B in range(a, I[0]+1):
                c = complete(a, z, I, B)
                out.append(dict(a=a, z=z, I=I, B=B, g0=c['g0'], n=c['n'], h=c['h'], e=c['e']))
                if c['res']:
                    hits.append((a, z, I, B, c['res']))
        print(a, len(S), flush=True)
        json.dump(out, open(OUT, 'w'))
    print('egyptian solutions', tot, 'records', len(out), 'hits', hits)
    json.dump(out, open(OUT, 'w'))

"""Enumerate strictly increasing inner words with defect f (default 3,4).

a < B < d1 < d2 < d3 < d4 < d5 (strictness is forced by the adjacent content
test: gcd(b_i,b_{i+1}) | z < a <= b_i).  So d1 >= a+2.  Solve
    a/z = P(d1..d5)/(d1...d5),  z = a-f.
Usage: py -X utf8 strictf.py AMIN AMAX F [OUT]
"""
from fractions import Fraction as Fr
from sys import argv
from egypt8 import cont, mergef, divs_from, complete
import json

def egypt_strict(a, f):
    z = a-f
    T = Fr(a, z)
    sols = []
    d1 = a+2
    while cont([d1, d1+1, d1+2, d1+3, d1+4]) >= T:
        if cont([d1]) < T:
            d2 = d1+1
            while cont([d1, d2, d2+1, d2+2, d2+3]) >= T:
                if cont([d1, d2]) < T:
                    d3 = d2+1
                    while cont([d1, d2, d3, d3+1, d3+2]) >= T:
                        R3 = cont([d1, d2, d3])
                        if R3 < T:
                            al = cont([d1, d2]); be = R3; r = T-R3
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
                                if d4 <= d3:
                                    continue
                                X5 = N//X4
                                num5 = X5+bn*rd
                                if num5 % (rn*bd):
                                    continue
                                d5 = num5//(rn*bd)
                                if d5 <= d4:
                                    continue
                                I = (d1, d2, d3, d4, d5)
                                assert cont(I) == T
                                sols.append(I)
                        d3 += 1
                d2 += 1
        d1 += 1
    return sols

if __name__ == '__main__':
    amin, amax, f = int(argv[1]), int(argv[2]), int(argv[3])
    out = argv[4] if len(argv) > 4 else f'strict_f{f}.json'
    recs = []
    for a in range(amin, amax+1):
        S = egypt_strict(a, f)
        for I in S:
            for B in range(a+1, I[0]):
                c = complete(a, a-f, I, B)
                recs.append(dict(a=a, z=a-f, I=I, B=B, g0=c['g0'], n=c['n'], h=c['h'], e=c['e'], res=c['res']))
        print(a, len(S), flush=True)
        json.dump(recs, open(out, 'w'))
    print('records', len(recs), 'hits', [r for r in recs if r['res']])

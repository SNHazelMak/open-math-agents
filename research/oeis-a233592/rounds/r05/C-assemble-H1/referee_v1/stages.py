# Referee: stage counts of enum_j.test_prefix and crosscheck rerun.
# Run from parent folder: py -X utf8 -B referee_v1\stages.py
import sys, os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from enum_j import f1_prefixes, f2_prefixes, crosscheck
from math import isqrt

stage = {"cand": 0, "den>0": 0, "A int": 0, "b4 int>=b3": 0}
def stages(b1, b2, b3, j, z, u):
    if z <= 0 or j*j*u >= b1*b1:
        return
    stage["cand"] += 1
    p = b1*b2*b3; Nu = b2*(b1+1) + b3*(b1+b2)
    al3 = b1*b2 + b1 + b2; al4 = p + Nu; ga4 = b1*(b2*b3 + b2 + b3)
    assert al4*z == j*p
    m = isqrt(j*j*u)
    den = p*p*m*m - u*ga4*ga4*z*z
    if den <= 0: return
    stage["den>0"] += 1
    num = 2*u*ga4*p*z*z
    if num % den: return
    stage["A int"] += 1
    A = num // den
    if A - b3*al3 > 0 and (A - b3*al3) % al4 == 0 and (A - b3*al3)//al4 >= b3:
        stage["b4 int>=b3"] += 1
        print("reaches b4 stage", (b1, b2, b3, j, u))

J = int(sys.argv[1]) if len(sys.argv) > 1 else 100
for j in range(2, J+1):
    for b in f1_prefixes(j):
        for u in (2, 3, 5, 6, 7):
            stages(*b, j, j-1, u)
    for b in f2_prefixes(j):
        stages(*b, j, j-2, 2)
print("J", J, stage)
crosscheck(B=20, J=40)

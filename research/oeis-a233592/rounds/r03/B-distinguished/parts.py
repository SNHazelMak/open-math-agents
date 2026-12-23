import sys
from fractions import Fraction as F
import sympy
from explore import dist_words
from verify_unit import data

def csq(n):
    a = 1
    for pr, e in sympy.factorint(n).items(): a *= pr**((e+1)//2)
    return a

L = int(sys.argv[1]); B = int(sys.argv[2])
tot = 0; s_new = 0; s_new2 = 0; s_all = 0; surv = []
for w, q in dist_words(L, B):
    D = data(w, q); tot += 1
    rho = D['r']**2 * D['u']
    den = rho.denominator; p = D['p']
    f = sympy.factorint(den)
    new = 1; pp = 1; two = 1
    for pr, e in f.items():
        if pr == 2: two *= pr**e
        elif p % pr == 0: pp *= pr**e
        else: new *= pr**e
    b1 = w[0]
    if csq(new) <= b1:
        s_new += 1
        if csq(new*two) <= b1:
            s_new2 += 1
            surv.append((w, q, sympy.factorint(pp), sympy.factorint(two), csq(new)))
    if csq(den) <= b1: s_all += 1
print('L', L, 'B', B, 'words', tot, 'survive new-prime test', s_new, 'survive new+2 test', s_new2, 'survive full (ii)', s_all)
for s in surv[:int(sys.argv[3]) if len(sys.argv) > 3 else 10]: print(s)

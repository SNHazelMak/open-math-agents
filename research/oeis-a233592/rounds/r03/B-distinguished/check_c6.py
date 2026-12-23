import sys
from math import gcd
from fractions import Fraction as F
import sympy
from explore import dist_words
from verify_unit import conts
# check C6: exact valuation of den(rho) at primes not dividing 2p
L = int(sys.argv[1]); B = int(sys.argv[2]); n = 0
for w, q in dist_words(L, B):
    pre = w[:-1]; al, ga = conts(pre)
    A, g, a1, g1 = al[L], ga[L], al[L-1], ga[L-1]
    p = 1
    for x in pre[:-1]: p *= x
    if L % 2 == 0: rho = F(a1*(a1*g + 2*p), g*g1*g1)
    else: rho = F(A*a1*a1, g1*(A*g1 + 2*p))
    den = rho.denominator
    v = lambda x, l: sympy.multiplicity(l, x)
    primes = set(sympy.primefactors(den)) | set(sympy.primefactors(g)) | set(sympy.primefactors(g1)) | set(sympy.primefactors(A))
    for l in primes:
        if (2*p) % l == 0: continue
        if L % 2 == 0: pred = 2*v(g1, l) + max(0, v(g, l) - v(a1, l))
        else: pred = v(A*g1 + 2*p, l) + max(0, v(g1, l) - v(A, l))
        assert v(den, l) == pred, (w, q, l)
    n += 1
print('C6 valuation formula verified on', n, 'words, L =', L)

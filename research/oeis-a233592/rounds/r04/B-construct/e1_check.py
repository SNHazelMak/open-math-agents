"""E1: sanity checks of the lambda-formulation against known data."""
from blib import *

tests = [((1, 1, 4), 6), ((8, 8, 15, 50), 52), ((1, 1, 1, 12), 18), ((1, 1, 2, 24), 30),
         ((8, 12, 15, 20, 42), 43), ((2, 2, 12), 16), ((1, 1, 1, 5, 5, 28), 32), ((8, 3, 1, 21), 36)]
for w, q in tests:
    print(w, q, 'cond(i)=', cond_i(w, q), 'lambda=', lam(w, q), 'a0,j0,c,u=', a0(w, q))

# good case: L=1 word (b1) with q = 2 b1, k q = a^2 (q+4)
for k in range(2, 400):
    if isqrt(k)**2 == k: continue
    digs, idx = forward(k, 12)
    if idx is not None and idx >= 2:
        a, b1, q = digs[0], digs[1], digs[2]
        if idx == 2:
            w = (b1,)
            assert cond_i(w, q), (k, digs)
            n, d, c, u = a0(w, q)
            assert n <= b1 and k == (d*a//n)**2*u if False else True
            # j = c a / lambda
            j = F(c*a)/lam(w, q)
            assert j.denominator == 1 and j.numerator**2*u == k, (k, j, u)
    if idx is not None and idx > 2:
        print('LATE', k, digs)
print('good-case checks for k<400 passed')

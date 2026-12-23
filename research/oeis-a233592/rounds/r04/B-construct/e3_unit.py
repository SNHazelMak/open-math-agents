"""E3: on the round-1 unit-branch n>=2 corpus, where do the primes of the unavoidable factor F go?
F = q+2 (n=2, L odd), F = q+4 part (n=2, L even); n=3 analogues.
"""
import ast, glob, os
from math import gcd
from fractions import Fraction as F
from blib import sqsplit, lam
from e2_stats import T_of

SRC = os.path.join('..', '..', 'r01', 'B-chain')
rows = []
for fn in sorted(glob.glob(os.path.join(SRC, 'bs_L*.txt'))):
    for line in open(fn):
        if line.startswith('('):
            w, q, n, a0 = ast.literal_eval(line.strip())
            rows.append((tuple(w), q, n, a0))
print(len(rows), 'rows')
for w, q, n, a0 in rows:
    L = len(w); t = w[-1]
    al, be, ga, de = T_of(list(w[:-1]))
    P = 1
    for x in w[:-1]: P *= x
    lm = lam(w, q); c, u = sqsplit(q*(q+4))
    n0 = (lm/c).numerator
    assert n0 == a0, (w, q, n0, a0)
    eps = 1 if L % 2 == 0 else -1
    R = lm*be/de
    print(f'L={L} n={n} eps={eps:+d} b1={w[0]} q={q} R={R} n0={n0} '
          f'g(q+2,be)={gcd(q+2,be)} g(q+2,ga)={gcd(q+2,ga)} g(q+4,be)={gcd(q+4,be)} g(q,be)={gcd(q,be)} '
          f'g(q+1,be)={gcd(q+1,be)} g(q+1,ga)={gcd(q+1,ga)} c={c} u={u}')

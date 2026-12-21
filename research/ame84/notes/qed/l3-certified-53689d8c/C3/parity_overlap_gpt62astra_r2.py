"""Symmetrized diagonal LP: product probability with the mandatory high parity."""
from fractions import Fraction as Q
from math import comb

import numpy as np
from scipy.optimize import linprog


types = [(a, b) for a in range(9) for b in range(9 - a) if (8-a-b) % 2 == 0]
moments = [(i, s-i) for s in range(5) for i in range(s+1)]
rhs = [Q(comb(8, i)*comb(8-i, j), 4**(i+j)) for i, j in moments]
rows = [[comb(a, i)*comb(b, j) for a, b in types] for i, j in moments]
target = [int(a == 8) for a, b in types]


def main():
    result = linprog(-np.array(target), A_eq=rows, b_eq=np.array(rhs, float),
                     bounds=(0, None), method="highs")
    assert result.success
    c = [Q(float(-x)).limit_denominator(100000) for x in result.eqlin.marginals]
    p = [Q(float(x)).limit_denominator(1000000) for x in result.x]
    for row, t in zip(rows, rhs):
        assert sum(x*v for x, v in zip(row, p)) == t
    for col, t in enumerate(target):
        assert sum(v*row[col] for v, row in zip(c, rows)) >= t
    assert all(v >= 0 for v in p)
    opt = sum(v*t for v,t in zip(c, rhs))
    assert opt == sum(v*t for v,t in zip(p, target))
    print("Maximum diagonal probability:", opt, "; per even high fiber:", 128*opt)
    print("Nonzero binomial-polynomial coefficients:", [(m,str(x)) for m,x in zip(moments,c) if x])
    print("Nonzero type masses:", [(m,str(x)) for m,x in zip(types,p) if x])


if __name__ == "__main__":
    main()

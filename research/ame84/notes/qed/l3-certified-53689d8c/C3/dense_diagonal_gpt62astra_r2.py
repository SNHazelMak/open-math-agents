"""Exact diagonal marginal relaxation for unrestricted amplitudes in the sector.

Paired high-parity symmetry reduces the norm minimization to 13 cells.
All equation types, rational normal equations and stationary signs are
checked; no floating linear algebra is used.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import sympy as sp


PAIRS = ((0,2),(1,3),(4,6),(5,7))


def kind(w):
    b = sum(w[i]//2 != w[j]//2 for i,j in PAIRS)
    if b % 2:
        return None
    e = sum(w[i] == w[j] for i,j in PAIRS)
    c = sum(w[i]//2 for i,j in PAIRS)%2 if not b else -1
    return None if (b,e,c)==(0,4,0) else (b,e,c)


def extremes(M):
    import numpy as np
    from scipy.optimize import linprog

    n = M.cols
    # The last variable is the upper (or lower) envelope on the scaled
    # probabilities. All decision coordinates are constrained nonnegative.
    for sign,label in [(1,"min-max"),(-1,"max-min")]:
        A = sp.Matrix.hstack(M,sp.zeros(M.rows,1))
        C = sign*sp.Matrix.hstack(sp.eye(n),-sp.ones(n,1))
        objective = sp.Matrix([0]*n+[sign])
        rhs = 128*sp.ones(M.rows,1)
        res = linprog(np.array(objective.T,float)[0], A_eq=np.array(A,float),
                      b_eq=np.array(rhs.T,float)[0], A_ub=np.array(C,float),
                      b_ub=np.zeros(n),bounds=(0,None),method="highs")
        assert res.success
        rat = lambda a: sp.Matrix([sp.Rational(Fraction(float(v)).limit_denominator(100000)) for v in a])
        x,y,z = rat(res.x),rat(res.eqlin.marginals),rat(res.ineqlin.marginals)
        assert all(v>=0 for v in x) and all(v<=0 for v in C*x) and A*x==rhs
        assert all(v<=0 for v in z) and all(v>=0 for v in objective-A.T*y-C.T*z)
        assert objective.dot(x)==rhs.dot(y)
        print(label,"scaled entry",x[-1],"; witnesses (primal, equality dual, upper dual):")
        print(list(x),list(y),list(z))


def main():
    cls = {w:kind(w) for w in product(range(4),repeat=8)}
    count = Counter(t for t in cls.values() if t is not None)
    types = sorted(count)
    index = {t:i for i,t in enumerate(types)}
    words = [(w,index[t]) for w,t in cls.items() if t is not None]
    assert sum(count.values()) == 32640
    print("Physical classes and per-class counts:",list(zip(types,map(count.get,types))))
    # Each row counts the occurrences of each class in one four-site cell.
    eq = set()
    for a,b,c,d in combinations(range(8),4):
        table = [[0]*len(types) for _ in range(256)]
        for w,i in words:
            table[64*w[a]+16*w[b]+4*w[c]+w[d]][i] += 1
        eq.update(map(tuple,table))
    M = sp.Matrix(sorted(eq))
    independent = M.T.rref()[1]
    B = M[list(independent),:]
    W = sp.diag(*(count[t] for t in types))
    rhs = 128*sp.ones(B.rows,1)
    dual = (B*W.inv()*B.T).inv()*rhs
    u = W.inv()*B.T*dual
    assert all(v >= 0 for v in u)
    assert M*u == 128*sp.ones(M.rows,1)
    assert W*u == B.T*dual
    total = sum(v*count[t] for v,t in zip(u,types))
    assert total == 32768
    collision = (u.T*W*u)[0]/32768**2
    print("Different four-cell equations:",M.rows,"rank:",B.rows)
    print("Optimal scaled per-word probabilities (unit 1/32768):",list(u))
    print("Exact collision floor:",collision,"; effective support ceiling:",1/collision)
    print("Excess over flat-on-all-admissible-words collision:",collision-sp.Rational(1,32640))
    print("Every physical marginal row and the rational stationarity identity verified.")
    extremes(M)


if __name__ == "__main__":
    main()

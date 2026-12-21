"""Fourier and spin-flip shadow LP for one forced full-weight Pauli."""
from collections import Counter

import numpy as np
from scipy.optimize import linprog
import sympy as sp


N = 8


def all_types():
    return [(N-a-b-c, a, b, c) for a in range(N+1)
            for b in range(N+1-a) for c in range(N+1-a-b)]


def type_of(w):
    if w <= 1:
        return w
    return 3 if w & 4 else 2


def pairing(i, j):
    return (((i & (j >> 2)) ^ ((i >> 2) & j)).bit_count() & 1)


def class_rows(digits):
    K = []
    for i in [0, 1, 2, 4]:
        r = [0]*4
        for j in range(16):
            char = (-1)**pairing(i, j)
            r[type_of(j)] += char
        K.append(r)
    def expand(T, m):
        coeff = {(0, 0, 0, 0): 1}
        for i, count in enumerate(m):
            for _ in range(count):
                nxt = Counter()
                for c, v in coeff.items():
                    for j in range(4):
                        d = list(c)
                        d[j] += 1
                        nxt[tuple(d)] += T[i][j]*v
                coeff = nxt
        return [coeff[t] for t in digits]
    return K, np.array([expand(K, m) for m in digits]), expand


def solve():
    types = all_types()
    K, F, expand = class_rows(types)
    # Squared overlap with a Pauli times the complex conjugate: nonnegative
    # for each Pauli, and NOT invariant under all Cliffords on the row label.
    # Build every distinct local row rather than identifying them by D type.
    L = sorted(set(tuple(sum((-1)**(pairing(i, j)+(j & (j >> 2)).bit_count())
                             for j in range(16) if type_of(j)==t) for t in range(4))
                   for i in range(16)))
    assert len(L) == 4, L
    shadows = np.array([expand(L, m) for m in types], dtype=int)
    support = [m for m in types if m in ((8,0,0,0),(0,8,0,0))
               or (m[3]%2==0 and m[0]<=3 and m[1]<=3)]
    def rep(m):
        return min(m,(m[1],m[0],m[2],m[3]))
    reps = sorted(set(map(rep,support)))
    M = np.array([[int(m in support and rep(m)==r) for r in reps] for m in types])
    equal = (F-4**N*np.eye(len(F),dtype=int)) @ M
    inequal = shadows @ M
    anchor = reps.index((0,8,0,0))
    bounds = [(0,1)]*len(reps)
    bounds[anchor]=(1,1)
    res = linprog(np.zeros(len(reps)), A_eq=equal, b_eq=np.zeros(len(equal)),
                  A_ub=-inequal, b_ub=np.zeros(len(inequal)), bounds=bounds,
                  method="highs", options={"primal_feasibility_tolerance":1e-9})
    print("Pauli types",len(types),"columns",len(reps),"K",K,"shadow rows",L)
    print("LP discovery result:",res.message)
    if res.success:
        zero = list(np.flatnonzero(res.x<1e-10))
        A = sp.Matrix(equal.tolist())
        eq = A.col_join(sp.eye(len(reps))[anchor,:])
        rhs = [0]*A.rows + [1]
        for j in zero:
            eq = eq.col_join(sp.eye(len(reps))[int(j),:])
            rhs.append(0)
        for j in np.flatnonzero(np.abs(inequal@res.x)<1e-6):
            eq = eq.col_join(sp.Matrix(inequal[int(j)].tolist()).T)
            rhs.append(0)
        x, free = eq.gauss_jordan_solve(sp.Matrix(rhs))
        assert not free.rows
        assert A*x == sp.zeros(A.rows,1)
        assert x[anchor]==1 and all(0<=v<=1 for v in x)
        shadows_eval = sp.Matrix(inequal.tolist())*x
        assert all(v>=0 for v in shadows_eval)
        print("Exact rational primal witness (per Pauli, types 0,D,C,A; swap 0,D as needed):")
        for r,v in zip(reps,x):
            if v: print(r,v)
        print("Independent degree-of-freedom count before positivity:",len(reps)-A.rank()-1)
        print("PASS exact Fourier equalities, shadow inequalities, bounds, stabilizer and zeros")


if __name__ == "__main__":
    solve()

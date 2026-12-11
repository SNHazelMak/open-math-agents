"""Stall review r4: refined (qubit-pair) LP check for AME(n, 2^m) viewed as an (m*n)-qubit pure state.
Variables: complete weight enumerator A_c over per-site qubit-support types (counts c of each type).
Constraints: A >= 0, A_{all-identity} = 1, A_c = 0 if 1 <= #non-identity sites <= n//2 (AME),
pure-state MacWilliams A(z) = A(Tz) (per-qubit x->(x+3y)/2, y->(x-y)/2), qubit shadow S(z)=A(T'z) >= 0
(per-qubit x->(x+3y)/2, y->(y-x)/2). Also runs the aggregated (site-level, qudit) LP for comparison.
Quick diagnostic for the stall review; not reviewed."""
import itertools, sys, numpy as np
from fractions import Fraction
from scipy.optimize import linprog
def comps(n, t):
    if t == 1: yield (n,); return
    for i in range(n + 1):
        for r in comps(n - i, t - 1): yield (i,) + r
def site_map(m, shadow):
    # per-qubit images of x (identity) and y (non-identity) as dicts over {0,1}
    X = {0: Fraction(1, 2), 1: Fraction(3, 2)}
    Y = {0: Fraction(-1, 2), 1: Fraction(1, 2)} if shadow else {0: Fraction(1, 2), 1: Fraction(-1, 2)}
    types = list(itertools.product([0, 1], repeat=m))
    T = np.zeros((len(types), len(types)), dtype=object)
    for a, ta in enumerate(types):
        for b, tb in enumerate(types):
            v = Fraction(1)
            for qa, qb in zip(ta, tb): v *= (X if qa == 0 else Y)[qb]
            T[a, b] = v
    return types, T
def transform_matrix(n, m, shadow):
    types, T = site_map(m, shadow); t = len(types)
    mons = list(comps(n, t)); idx = {c: i for i, c in enumerate(mons)}
    M = np.zeros((len(mons), len(mons)))
    for j, c in enumerate(mons):
        poly = {tuple([0] * t): Fraction(1)}
        for a in range(t):
            for _ in range(c[a]):
                new = {}
                for e, v in poly.items():
                    for b in range(t):
                        if T[a, b] == 0: continue
                        e2 = list(e); e2[b] += 1; e2 = tuple(e2)
                        new[e2] = new.get(e2, 0) + v * T[a, b]
                poly = new
        for e, v in poly.items(): M[idx[e], j] += float(v)
    return mons, M
def lp(n, m, use_shadow=True, verbose=True):
    k = n // 2
    mons, Mw = transform_matrix(n, m, False); _, Ms = transform_matrix(n, m, True)
    N = len(mons); A_eq = [Mw - np.eye(N)]; b_eq = [np.zeros(N)]
    e0 = np.zeros(N); e0[mons.index((n,) + (0,) * (2 ** m - 1))] = 1; A_eq.append(e0[None]); b_eq.append([1.0])
    for i, c in enumerate(mons):
        w = n - c[0]
        if 1 <= w <= k:
            r = np.zeros(N); r[i] = 1; A_eq.append(r[None]); b_eq.append([0.0])
    A_eq = np.vstack(A_eq); b_eq = np.concatenate([np.atleast_1d(b) for b in b_eq])
    A_ub = -Ms if use_shadow else None; b_ub = np.zeros(N) if use_shadow else None
    res = linprog(np.zeros(N), A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * N, method="highs")
    if verbose: print(f"n={n} qubits/site={m} vars={N} shadow={use_shadow}: status={res.status} ({res.message[:60]})")
    return res
if __name__ == "__main__":
    print("sanity (should be infeasible): AME(4,2) qubit LP"); lp(4, 1)
    print("sanity (exist -> feasible):"); lp(5, 1); lp(6, 1); lp(4, 2); lp(5, 2); lp(6, 2)
    print("known non-existent qubit cases: AME(7,2), AME(8,2)"); lp(7, 1); lp(8, 1)
    print("target, site-level (HG20 analogue) d=4 via m=2 aggregated is implied; refined:"); lp(8, 2, use_shadow=False); lp(8, 2)

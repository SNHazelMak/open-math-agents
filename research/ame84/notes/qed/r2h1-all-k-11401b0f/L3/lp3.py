"""Three-class (I / diagonal D / off-diagonal O per ququart site) weight-enumerator LP, no shadow.
Exact rational purity map: A(x,y,w) = 4^{-n} A(x+3y+12w, x+3y-4w, x-y).
Usage: python lp3.py n kunif flat
"""
import sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import sympy as sp

n, kunif, flat = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
x, y, w = sp.symbols('x y w')
mons = [(i, j, n - i - j) for i in range(n + 1) for j in range(n + 1 - i)]
idx = {m: t for t, m in enumerate(mons)}
N = len(mons)
K = np.zeros((N, N), dtype=object)
for c, (i, j, k) in enumerate(mons):
    p = sp.Poly(sp.expand((x + 3 * y + 12 * w) ** i * (x + 3 * y - 4 * w) ** j * (x - y) ** k), x, y, w)
    for (a, b, d), v in zip(p.monoms(), p.coeffs()):
        K[idx[(a, b, d)], c] = int(v)
from math import comb
size = {m: comb(n, m[0]) * comb(n - m[0], m[1]) * 3 ** m[1] * 12 ** m[2] for m in mons}
D = np.array([float(size[m]) for m in mons])
Kf = K.astype(float) * D[None, :] / D[:, None]
scale = 4 ** n
Aeq = np.vstack([(Kf - scale * np.eye(N)) / scale, np.eye(N)[[idx[(n, 0, 0)]]]])
beq = np.concatenate([np.zeros(N), [1.0]])
bounds = []
for m in mons:
    wt = n - m[0]
    if 1 <= wt <= kunif or (flat and wt >= 1 and m[2] == 0):
        bounds.append((0, 0))
    else:
        bounds.append((0, 1))
res = linprog(np.zeros(N), A_eq=Aeq, b_eq=beq, bounds=bounds, method='highs')
print(f'n={n} k={kunif} flat={flat} status={res.status} {res.message}')
if res.status == 0:
    for m, v in zip(mons, res.x):
        if v > 1e-12:
            print(m, v * size[m])

# ---- exact rational verification of the vertex returned by HiGHS ----
if res.status == 0:
    a = sp.symbols('a0:%d' % N)
    fixed = {}
    for t, (v, bd) in enumerate(zip(res.x, bounds)):
        if bd == (0, 0) or abs(v) < 1e-9:
            fixed[a[t]] = 0
        elif abs(v - 1) < 1e-9:
            fixed[a[t]] = 1
    free = [a[t] for t in range(N) if a[t] not in fixed]
    # equations in terms of A_m = size_m * a_m:  sum_m' K[m][m'] A_m' = 4^n A_m,  A_identity = 1
    eqs = []
    for r in range(N):
        e = sum(int(K[r, c]) * size[mons[c]] * a[c] for c in range(N) if K[r, c] != 0) - scale * size[mons[r]] * a[r]
        eqs.append(sp.expand(e.subs(fixed)))
    eqs.append(a[idx[(n, 0, 0)]].subs(fixed) - 1)
    sol = sp.linsolve([e for e in eqs if e != 0], free)
    sol = list(sol)
    print('exact solve: number of solution families', len(sol))
    s0 = dict(zip(free, sol[0]))
    params = set().union(*[sp.sympify(v).free_symbols for v in s0.values()])
    print('free parameters left:', params)
    s0 = {k: sp.nsimplify(sp.sympify(v).subs({p: 0 for p in params})) for k, v in s0.items()}
    full = {**fixed, **s0}
    vals = [sp.Rational(full[a[t]]) for t in range(N)]
    ok_eq = all(sp.expand(e.subs(full)) == 0 for e in eqs[:-1]) and vals[idx[(n, 0, 0)]] == 1
    ok_bd = all(0 <= v <= 1 for v in vals) and all(vals[t] == 0 for t, bd in enumerate(bounds) if bd == (0, 0))
    print('EXACT rational point: equalities hold =', ok_eq, '; bounds hold =', ok_bd)
    for m, v in zip(mons, vals):
        if v != 0:
            print('  A', m, '=', v * size[m])

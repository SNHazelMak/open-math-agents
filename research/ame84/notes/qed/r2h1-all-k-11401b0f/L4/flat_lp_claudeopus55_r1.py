"""Flat-support weight-enumerator LP for H1 witnesses of multiplicity k (L4, prover claudeopus55, round 1).

By Lemma 2 (plan.md) an H1 witness (C, z) of multiplicity k gives the pure state
    psi = N^{-1/2} sum_{x in C} zeta^{z_x} |x>,   N = |C| = 4^{n/2} k   (n = 8: N = 256 k),
which is AME(n,4).  Identify each site Q = {0,1,2,3} with two qubits (Q = F_2^2); use the 2n-qubit Pauli basis.
Per qubit classes I, Z, N = {X, Y}; per site the six unordered classes II, IZ, ZZ, IN, ZN, NN (sizes 1,2,1,4,4,4).
A_m = class sum of |<psi|E|psi>|^2 over Paulis E of site-class composition m.  Variables are scaled:
a_m = A_m / |class m| in [0, 1]   and   c_j = Acl_j / (C(n,j) 3^j) in [0, 1].

Constraints (each an exact consequence of a witness; see the note, section 5):
  (P) pure-state identity  |<E>|^2 = 2^{-2n} sum_F chi(E,F) |<F>|^2, class-summed
  (S) Rains shadow         2^{-2n} sum_F chi(E,F) (-1)^{wt F} |<F>|^2 >= 0, class-summed
  (U) A_id = 1, A_m = 0 for 1 <= site weight <= n/2
  (X) sum_{m : X-weight j} A_m = (4^n / N) Acl_j,  Acl_j = N^{-1} #{(x,y) in C^2 : d(x,y) = j}
  (Z) sum_{m : X-weight 0, weight i} A_m = N^{-1} sum_j Acl_j K_i(j)   (Krawtchouk, q = 4)
  (C) Acl_0 = 1, Acl >= 0, sum_j Acl_j = N;  option mind3: Acl_1 = Acl_2 = 0.
Usage: [set LP_N=n]  python flat_lp_claudeopus55_r1.py kmin kmax [mind3 0/1]
Status 0 = feasible (no conclusion); 2 = infeasible (must then be certified exactly by flat_lp_cert_*.py).
"""
import sys, itertools, os
from math import comb, factorial
import numpy as np
from scipy.optimize import linprog

TQ = {('I', 'I'): 1, ('I', 'Z'): 1, ('I', 'N'): 1,
      ('Z', 'I'): 1, ('Z', 'Z'): 1, ('Z', 'N'): -1,
      ('N', 'I'): 2, ('N', 'Z'): -2, ('N', 'N'): 0}
SIGNQ = {'I': 1, 'Z': -1, 'N': -1}
SITE = [('I', 'I'), ('I', 'Z'), ('Z', 'Z'), ('I', 'N'), ('Z', 'N'), ('N', 'N')]
SIZE = [1, 2, 1, 4, 4, 4]
n = int(os.environ.get('LP_N', '8'))
H = n // 2


def site_T(shadow):
    T = [[0] * 6 for _ in range(6)]
    for i, (a, b) in enumerate(SITE):
        members = {(a, b), (b, a)}
        for j, F in enumerate(SITE):
            s = sum(TQ[(e1, F[0])] * TQ[(e2, F[1])] for (e1, e2) in members)
            if shadow:
                s *= SIGNQ[F[0]] * SIGNQ[F[1]]
            T[i][j] = s
    return T


def compositions(total, parts):
    for c in itertools.combinations(range(total + parts - 1), parts - 1):
        prev, out = -1, []
        for x in c:
            out.append(x - prev - 1); prev = x
        out.append(total + parts - 1 - prev - 1)
        yield tuple(out)


def polymul(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items():
            m = tuple(i + j for i, j in zip(a, b))
            r[m] = r.get(m, 0) + x * y
    return r


def transform(T, comps, idx):
    """Integer matrix K[mE][mF] = sum_{E in class mE} chi(E, F) for any fixed F in class mF."""
    lin = [{tuple(1 if t == i else 0 for t in range(6)): T[i][j] for i in range(6) if T[i][j]} for j in range(6)]
    powers = []
    for j in range(6):
        pw = [{(0,) * 6: 1}]
        for _ in range(n):
            pw.append(polymul(pw[-1], lin[j]))
        powers.append(pw)
    K = [[0] * len(comps) for _ in comps]
    for col, mF in enumerate(comps):
        p = {(0,) * 6: 1}
        for j in range(6):
            if mF[j]:
                p = polymul(p, powers[j][mF[j]])
        for mE, v in p.items():
            K[idx[mE]][col] = v
    return K


def class_size(m):
    s = factorial(sum(m))
    for x, c in zip(m, SIZE):
        s = s // factorial(x) * c ** x
    return s


def kraw(i, j, q=4):
    return sum((-1) ** s * (q - 1) ** (i - s) * comb(j, s) * comb(n - j, i - s) for s in range(i + 1))


comps = list(compositions(n, 6))
idx = {m: i for i, m in enumerate(comps)}
NM = len(comps)
K = transform(site_T(False), comps, idx)
Ks = transform(site_T(True), comps, idx)
weight = [n - m[0] for m in comps]
xweight = [m[3] + m[4] + m[5] for m in comps]
csize = [class_size(m) for m in comps]
ident = idx[(n, 0, 0, 0, 0, 0)]
NV = NM + n + 1
dsize = [comb(n, j) * 3 ** j for j in range(n + 1)]


def build(k, mind3):
    """Exact constraint data in the SCALED variables (a_m, c_j), as python Fractions.
    Returns eq rows (list of (dict col->coef, rhs)), ub rows (dict, rhs) meaning row.x <= rhs, and bounds."""
    from fractions import Fraction as Fr
    N = 4 ** H * k
    Q = 4 ** n
    eq, ub = [], []
    for r in range(NM):   # (P): sum_c K[r][c] size_c a_c - Q size_r a_r = 0, divided by Q size_r
        row = {}
        for c in range(NM):
            if K[r][c]:
                row[c] = Fr(K[r][c] * csize[c], Q * csize[r])
        row[r] = row.get(r, Fr(0)) - 1
        eq.append((row, Fr(0)))
    eq.append(({ident: Fr(1)}, Fr(1)))
    for j in range(n + 1):   # (X): sum_{xw=j} size a - (Q/N) dsize_j c_j = 0, divided by (Q/N) dsize_j
        s = Fr(Q, N) * dsize[j]
        row = {c: Fr(csize[c]) / s for c in range(NM) if xweight[c] == j}
        row[NM + j] = Fr(-1)
        eq.append((row, Fr(0)))
    for i in range(n + 1):   # (Z): sum_{xw=0,wt=i} size a - N^{-1} sum_j K_i(j) dsize_j c_j = 0
        row = {c: Fr(csize[c]) for c in range(NM) if xweight[c] == 0 and weight[c] == i}
        for j in range(n + 1):
            v = Fr(kraw(i, j) * dsize[j], N)
            if v:
                row[NM + j] = row.get(NM + j, Fr(0)) - v
        norm = max(abs(v) for v in row.values())
        eq.append(({c: v / norm for c, v in row.items()}, Fr(0)))
    eq.append(({NM: Fr(1)}, Fr(1)))   # Acl_0 = 1 (dsize_0 = 1)
    eq.append(({NM + j: Fr(dsize[j], N) for j in range(n + 1)}, Fr(1)))   # sum Acl = N
    for r in range(NM):   # (S): -sum_c Ks[r][c] size_c a_c <= 0, divided by max |coef|
        row = {c: Fr(-Ks[r][c] * csize[c]) for c in range(NM) if Ks[r][c]}
        norm = max(abs(v) for v in row.values())
        ub.append(({c: v / norm for c, v in row.items()}, Fr(0)))
    bounds = []
    for c in range(NM):
        bounds.append((0, 0) if 1 <= weight[c] <= H else (0, 1))
    for j in range(n + 1):
        bounds.append((0, 0) if (mind3 and j in (1, 2)) else (0, 1))
    return eq, ub, bounds


def dense(rows):
    M = np.zeros((len(rows), NV))
    for i, (row, _) in enumerate(rows):
        for c, v in row.items():
            M[i, c] = float(v)
    return M, np.array([float(r) for _, r in rows])


def solve(k, mind3):
    eq, ub, bounds = build(k, mind3)
    Aeq, beq = dense(eq)
    Aub, bub = dense(ub)
    res = linprog(np.zeros(NV), A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=bounds,
                  method=os.environ.get('LP_METHOD', 'highs'), options={'time_limit': float(os.environ.get('LP_TIME', '900'))})
    return res


if __name__ == '__main__':
    kmin, kmax = int(sys.argv[1]), int(sys.argv[2])
    mind3 = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    for k in range(kmin, kmax + 1):
        res = solve(k, mind3)
        extra = ''
        if res.status == 0:
            acl = [res.x[NM + j] * dsize[j] for j in range(n + 1)]
            extra = ' Acl=' + ','.join(f'{v:.3f}' for v in acl)
        print(f'n={n} k={k} mind3={mind3} status={res.status} ({res.message.split(".")[0]}){extra}', flush=True)

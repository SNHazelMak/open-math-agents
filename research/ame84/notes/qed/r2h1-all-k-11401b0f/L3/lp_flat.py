"""Refined weight-enumerator LP for flat-modulus k-uniform states on n sites of two qubits each.

Per qubit Pauli classes: I, Z, N = {X, Y}.  Per site (unordered pair of qubit classes):
  0 II, 1 IZ, 2 ZZ, 3 IN, 4 ZN, 5 NN.
A_m (m = composition of n into the 6 site classes) is the class sum of A_E = |<psi|E|psi>|^2.
Constraints (all exact for any pure state on 2n qubits):
  purity   : A = 2^{-2n} K A          (quantum MacWilliams, class-summed)
  shadow   : 2^{-2n} K' A >= 0        (Rains shadow, class-summed)
  A >= 0, A_identity = 1
  uniform  : A_m = 0 if 1 <= #non-II sites <= kunif
  flat     : A_m = 0 if m nonidentity and only classes II, IZ, ZZ (diagonal Paulis) occur
Usage: python lp_flat.py n kunif flat(0/1)
"""
import sys, itertools
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

QCL = ['I', 'Z', 'N']
# T[cE][cF] = sum_{E in class cE} chi(E, F) for any F in class cF (chi = +1 commute, -1 anticommute)
TQ = {('I', 'I'): 1, ('I', 'Z'): 1, ('I', 'N'): 1,
      ('Z', 'I'): 1, ('Z', 'Z'): 1, ('Z', 'N'): -1,
      ('N', 'I'): 2, ('N', 'Z'): -2, ('N', 'N'): 0}
SIGNQ = {'I': 1, 'Z': -1, 'N': -1}  # (-1)^{wt F} per qubit in the shadow
SITE = [('I', 'I'), ('I', 'Z'), ('Z', 'Z'), ('I', 'N'), ('Z', 'N'), ('N', 'N')]


def site_members(c):
    a, b = c
    return {(a, b), (b, a)}  # ordered qubit-class pairs in this unordered site class


def site_T(shadow):
    T = np.zeros((6, 6), dtype=object)
    for i, cE in enumerate(SITE):
        for j, cF in enumerate(SITE):
            F = cF  # representative ordered pair
            s = 0
            for (e1, e2) in site_members(cE):
                s += TQ[(e1, F[0])] * TQ[(e2, F[1])]
            if shadow:
                s *= SIGNQ[F[0]] * SIGNQ[F[1]]
            T[i, j] = s
    return T


def compositions(n, k):
    for c in itertools.combinations(range(n + k - 1), k - 1):
        prev = -1
        out = []
        for x in c:
            out.append(x - prev - 1)
            prev = x
        out.append(n + k - 1 - prev - 1)
        yield tuple(out)


def polymul(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items():
            m = tuple(i + j for i, j in zip(a, b))
            r[m] = r.get(m, 0) + x * y
    return r


def transform_matrix(n, T, comps, idx):
    """K[m_E][m_F]: coefficient so that (class-summed transform)_mE = sum_mF K A_mF."""
    lin = []
    for j in range(6):
        lin.append({tuple(1 if t == i else 0 for t in range(6)): int(T[i, j]) for i in range(6) if T[i, j] != 0})
    powers = []
    for j in range(6):
        pw = [{(0,) * 6: 1}]
        for e in range(n):
            pw.append(polymul(pw[-1], lin[j]))
        powers.append(pw)
    K = np.zeros((len(comps), len(comps)), dtype=object)
    for col, mF in enumerate(comps):
        p = {(0,) * 6: 1}
        for j in range(6):
            if mF[j]:
                p = polymul(p, powers[j][mF[j]])
        for mE, v in p.items():
            K[idx[mE], col] = v
    return K


def build(n, kunif, flat):
    comps = list(compositions(n, 6))
    idx = {m: i for i, m in enumerate(comps)}
    K = transform_matrix(n, site_T(False), comps, idx)
    Ks = transform_matrix(n, site_T(True), comps, idx)
    N = len(comps)
    ident = idx[(n, 0, 0, 0, 0, 0)]
    zero = []
    for m in comps:
        w = n - m[0]
        if 1 <= w <= kunif:
            zero.append(idx[m])
        elif flat and w >= 1 and m[3] == m[4] == m[5] == 0:
            zero.append(idx[m])
    return comps, idx, K, Ks, ident, sorted(set(zero))


SIZE = [1, 2, 1, 4, 4, 4]


def class_size(m):
    from math import factorial
    s = factorial(sum(m))
    for x, c in zip(m, SIZE):
        s = s // factorial(x) * c ** x
    return s


def solve(n, kunif, flat):
    comps, idx, K, Ks, ident, zero = build(n, kunif, flat)
    N = len(comps)
    scale = 4 ** n
    # variables a_m = A_m / |class m| (per-Pauli average, in [0,1])
    D = np.array([float(class_size(m)) for m in comps])
    K = (K.astype(float) * D[None, :]) / D[:, None]
    Ks = (Ks.astype(float) * D[None, :]) / D[:, None]
    Aeq = (K - scale * np.eye(N)) / scale
    beq = np.zeros(N)
    rows = [Aeq]
    bs = [beq]
    e = np.zeros((1, N)); e[0, ident] = 1
    rows.append(e); bs.append(np.array([1.0]))
    Aeq = np.vstack(rows); beq = np.concatenate(bs)
    bounds = [(0, 1)] * N
    for z in zero:
        bounds[z] = (0, 0)
    Aub = -Ks / scale
    bub = np.zeros(N)
    res = linprog(np.zeros(N), A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=bounds, method=(sys.argv[4] if len(sys.argv)>4 else 'highs'))
    if res.status == 0:
        xs = res.x
        print('max |purity/identity residual| =', float(np.max(np.abs(Aeq @ xs - beq))))
        print('min shadow value (scaled) =', float(np.min(-(Aub @ xs))), ' min variable =', float(np.min(xs)))
        D = np.array([float(class_size(m)) for m in comps])
        tot = {}
        for m, v, d in zip(comps, xs, D):
            w = n - m[0]
            tot[w] = tot.get(w, 0.0) + v * d
        print('site-weight enumerator A_w =', {w: round(t, 6) for w, t in sorted(tot.items())})
    return res, comps


if __name__ == '__main__':
    n, kunif, flat = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    res, comps = solve(n, kunif, flat)
    print(f'n={n} k={kunif} flat={flat} vars={len(comps)} status={res.status} msg={res.message}')

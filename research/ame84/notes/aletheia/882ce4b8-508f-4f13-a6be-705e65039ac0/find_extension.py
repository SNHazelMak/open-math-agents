"""Discover a candidate extension by two LPs, not an SDP or a dual reduction.

The small archived permutations are only a way to propose equal orbit masses.
The output contains all 8192 masses; verification need not trust that symmetry.
"""
import gzip
import json
import sys
from fractions import Fraction
from math import lcm

import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

from cert_verify import B6, DIGITS, HERE, N, OLD, sector

sys.path.insert(0, str(B6))
import pair_lp as lp


def candidate_groups():
    roots = list(range(8192))

    def root(k):
        while roots[k] != k:
            roots[k] = k = roots[roots[k]]
        return k

    with np.load(OLD / "orbit_perms.npz") as f:
        for key in f.files:
            for k, v in enumerate(f[key]):
                u, v = root(k), root(v)
                roots[max(u, v)] = min(u, v)
    return np.unique([root(k) for k in range(8192)], return_inverse=True)[1]


def class_rows():
    orb, _ = sector()
    group = candidate_groups()
    n = 1 + max(group)
    # Columns: +/- 4 times the readout for unit *per-orbit* mass in
    # group j. Dropping a row's fixed unit phase does not change its box.
    W = np.array([[(-1)**lp.form(x, t) for t in range(16)] for x in range(16)])
    theta = np.array([(-1)**sum(lp.trans(int(t)) for t in row) for row in DIGITS])
    tables = []
    for sign in (np.ones(N, dtype=int), theta):
        M = np.zeros((N, n), dtype=np.int32)
        M[orb.ravel(), np.repeat(group, 4)] = sign[orb.ravel()]
        M = M.reshape((16,) * 4 + (n,))
        for ax in range(4):
            M = np.moveaxis(np.tensordot(W, M, axes=([1], [ax])), 0, ax)
        tables.append(M.reshape(N, n))
    return np.vstack(tables), group


def orbit_distribution(rows, group):
    with np.load(OLD / "witness_class0_float.npz") as f:
        old = np.r_[f["aL"], f["aG"]]
    sizes = np.bincount(group)
    R = np.unique(rows[old == 0], axis=0)
    R = R[np.any(R, axis=1)]
    # Penalize excursions at small old bounds, with dyadic scales so that
    # basic solutions can have small rational coordinates.
    active = (old > 0) & (old < 1)
    scales = 2.0**np.floor(np.log2(np.sqrt(old[active])))
    ub = np.unique(rows[active] / scales[:, None], axis=0)
    ub = np.vstack([ub, -ub])
    eq = np.vstack([sizes, R])
    n = len(sizes)
    target = np.r_[1, np.zeros(len(R))]
    res = linprog(np.r_[np.zeros(n), 1.0], A_eq=np.c_[eq, np.zeros(len(eq))],
                  b_eq=target, A_ub=np.c_[ub, -4 * np.ones(len(ub))], b_ub=np.zeros(len(ub)),
                  bounds=(0, None), method="highs", options={"threads": 1})
    assert res.success, res.message
    # Round only free coordinates, solve the equality rows exactly.
    keep = np.flatnonzero(res.x[:-1] > 1e-12)
    E, piv = Matrix(np.c_[eq[:, keep], target.astype(int)].tolist()).rref()
    assert len(keep) not in piv
    vals = [Fraction(float(t)).limit_denominator(10**8) for t in res.x[keep]]
    for j, k in enumerate(piv):
        vals[k] = Fraction(E[j, -1]) - sum(Fraction(E[j, i]) * vals[i]
                                           for i in range(len(keep)) if i not in piv)
    z = [Fraction(0)] * n
    for i, t in zip(keep, vals):
        z[i] = t
    assert min(z) >= 0 and sum(int(s) * v for s, v in zip(sizes, z)) == 1
    den = lcm(*(v.denominator for v in z))
    nums = [int(v * den) for v in z]
    if max(nums).bit_length() + int(max(sizes)).bit_length() + n.bit_length() + 3 < 63:
        amps = rows @ np.array(nums, dtype=np.int64)
    else:
        amps = rows @ np.array(nums, dtype=object)
    assert not np.any(amps[old == 0])
    print("first LP: objective", res.fun, "per-orbit denominator", den, flush=True)
    return den, [nums[i] for i in group], np.asarray(amps / (4 * den), dtype=float)**2


def class_columns(cols):
    _, pair, *_ = lp.classes()
    hs = {h: i for i, h in enumerate(lp.histograms(4, 16))}
    back = {h: k for k, cc in enumerate(cols) for h in cc}
    out = []
    for shift in (0, 4):
        local = [pair[x ^ shift, x] for x in range(16)]
        for xs in DIGITS:
            h = lp.histogram((local[x] for x in xs), 16)
            out.append(back.get(hs[h], -1))
    return np.array(out, dtype=int)


def solve_table(squares):
    eq, sh, anchor, bad, cols = lp.problem(4)
    col = class_columns(cols)
    lower = np.zeros(len(cols))
    assert not squares[col < 0].any()
    np.maximum.at(lower, col[col >= 0], squares[col >= 0])
    print("columns with positive lower bounds:", np.count_nonzero(lower), flush=True)
    extra = lp.moment_rows(cols)
    E = np.vstack([eq, sh[bad]])
    a, K = lp.chart(E, anchor)
    b = sh @ a / N
    J = sh @ K / N
    cap = np.full(len(a), 1/33)
    cap[anchor] = 1
    rhs = [a-lower, cap-a, b, 1/33-b]
    rows = [K, -K, J, -J]
    for _, row, target in extra:
        rows.append((row @ K / target)[None, :])
        rhs.append([row @ a / target - 1])
    M, v = np.vstack(rows), np.concatenate(rhs)
    norms = np.linalg.norm(M, axis=1)
    act = norms > 1e-9
    assert min(v[~act]) > -1e-9
    scale = np.maximum(1, norms[act])
    res = linprog(np.r_[np.zeros(K.shape[1]), -1.0],
                  A_ub=np.c_[-M[act] / scale[:, None], np.ones(sum(act))],
                  b_ub=N*v[act]/scale, bounds=(None, None), method="highs-ipm",
                  options={"threads": 1, "primal_feasibility_tolerance": 1e-9})
    print("second LP:", res.message, "common scaled margin",
          -res.fun if res.success else None, flush=True)
    assert res.success and res.fun < -1e-8
    w = lp.rationalize(E, anchor, a + K @ res.x[:-1] / N)
    lp.verify(eq, sh, anchor, bad, extra, w, cols)
    return w


def main():
    from check_extension import check

    rows, group = class_rows()
    d, p, squares = orbit_distribution(rows, group)
    a = solve_table(squares)
    data = {"p_den": str(d), "p_num": list(map(str, p)), "primal": a}
    check(data)
    saved = (HERE / "extended_primal.json.gz").read_bytes()
    found = gzip.compress(json.dumps(data, separators=(",", ":")).encode("ascii"), mtime=0)
    print("rediscovered primal byte-for-byte identical:", found == saved)


if __name__ == "__main__":
    main()

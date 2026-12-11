"""Test 2 for r5s3: sparsity-aware discrete PT + non-2-transitive PSL/AGL subgroups + non-hexacode (6,4) check."""
from __future__ import annotations
import math, sys, time
import numpy as np

sys.path.insert(0, ".")
sys.path.insert(0, "analysis")
from engine.core import Problem
from r5s3_diag import build_groups, closure, entangling_monomials, monomial_orbits, cut_orbits
from r5s3_pt_test import build_basis_matrix, eval_cuts_c64


def extra_groups(n: int):
    g = build_groups(n)
    if n >= 4:
        g[f"Z_{n-1}_bord"] = closure([(0,) + tuple(1 + ((i + 1) % (n - 1)) for i in range(n - 1))], n)
    if n == 8:
        # F_21 = Z_7 rtimes Z_3 (point stabilizer of 7 in PSL(2,7))
        # On 0..6: x -> x+1 mod 7 and x -> 2x mod 7, fixing 7
        g["F21_PSL"] = closure([
            tuple((i + 1) % 7 for i in range(7)) + (7,),
            tuple((2 * i) % 7 for i in range(7)) + (7,),
        ], 8)
        # Z_2^3 (translation subgroup of AGL(1,8), regular on 8 points)
        g["Z2x3_AGL"] = closure([
            tuple(i ^ 1 for i in range(8)),
            tuple(i ^ 2 for i in range(8)),
            tuple(i ^ 4 for i in range(8)),
        ], 8)
        # S_4 subgroup of PSL(2,7) (order 24, transitive on 8 points!)
        # Find one inside PSL(2,7): elements of order 3 & 4
        psl = g["PSL(2,7)"]
        # Pick an order-4 element and an order-3 element whose closure has order 24
        ord4 = [p for p in psl if p != tuple(range(8)) and
                tuple(p[p[i]] for i in range(8)) != tuple(range(8)) and
                tuple(p[p[p[p[i]]]] for i in range(8)) == tuple(range(8))]
        ord3 = [p for p in psl if p != tuple(range(8)) and
                tuple(p[p[p[i]]] for i in range(8)) == tuple(range(8))]
        for a in ord4[:10]:
            found = False
            for b in ord3:
                H = closure([a, b], 8)
                if len(H) == 24:
                    g["S4_PSL"] = H
                    found = True
                    break
            if found:
                break
    return g


def run_sparse_pt(P: Problem, B: np.ndarray, degs: np.ndarray, reps, wts, q: int,
                  budget_s: float, seed: int = 0, n_rep: int = 8, force_cubic: bool = False):
    rng = np.random.default_rng(seed)
    K, N = B.shape
    D = P.D
    shape = P.shape
    perms = [P.cuts[i][0] + P.cuts[i][1] for i in reps]
    wts_arr = np.array(wts, dtype=np.float64)
    tot_cuts = float(wts_arr.sum())
    eye64 = np.eye(D, dtype=np.complex64)
    lut = (np.exp(2j * np.pi * np.arange(q) / q) / math.sqrt(N)).astype(np.complex64)

    temps = np.geomspace(1e-4, 0.25, n_rep)
    deg2_idx = np.flatnonzero(degs == 2)
    deg3_idx = np.flatnonzero(degs == 3)

    # Diverse initialization: sparse quadratic, sparse quadratic+cubic, denser cubic
    C = np.zeros((n_rep, K), dtype=np.int16)
    for r in range(n_rep):
        if r % 3 == 0 and len(deg2_idx) > 0:
            # Sparse deg-2 + optional small deg-3
            mask2 = rng.random(len(deg2_idx)) < 0.45
            vals2 = rng.choice([q // 2, q // 4 if q % 4 == 0 else 1, (3 * q) // 4 if q % 4 == 0 else q - 1], size=mask2.sum()) if q >= 4 else rng.integers(1, q, size=mask2.sum())
            C[r, deg2_idx[mask2]] = vals2 % q
            if force_cubic and len(deg3_idx) > 0:
                j3 = rng.choice(deg3_idx, size=min(4, len(deg3_idx)), replace=False)
                C[r, j3] = rng.integers(1, q, size=len(j3))
        elif r % 3 == 1:
            # Sparse mixed deg-2 and deg-3
            p_nz = min(0.35, 12.0 / max(K, 1))
            mask = rng.random(K) < p_nz
            C[r, mask] = rng.integers(1, q, size=mask.sum())
        else:
            # Moderate density
            p_nz = min(0.6, 25.0 / max(K, 1))
            mask = rng.random(K) < p_nz
            C[r, mask] = rng.integers(1, q, size=mask.sum())

    F = (C @ B) % q
    E = np.empty(n_rep, dtype=np.float64)
    M_err = np.empty(n_rep, dtype=np.float64)
    for r in range(n_rep):
        errs = eval_cuts_c64(lut[F[r]], shape, D, perms, eye64)
        E[r] = float(np.dot(wts_arr, errs * errs)) / tot_cuts
        M_err[r] = float(errs.max())

    best_idx = int(np.argmin(M_err))
    best_c = C[best_idx].copy()
    best_merr = float(M_err[best_idx])
    best_e = float(E[best_idx])
    t0 = time.perf_counter()
    steps = 0
    half = q // 2

    while time.perf_counter() - t0 < budget_s and best_merr > 1e-6:
        for r in range(n_rep):
            # Choose coordinate: bias toward deg-2 or active/sparse coordinates
            mv = rng.random()
            if mv < 0.45 and len(deg2_idx) > 0:
                j = int(deg2_idx[rng.integers(len(deg2_idx))])
            elif mv < 0.70:
                nz = np.flatnonzero(C[r])
                if len(nz) > 0:
                    j = int(nz[rng.integers(len(nz))])
                else:
                    j = int(rng.integers(K))
            else:
                j = int(rng.integers(K))

            old_v = int(C[r, j])
            # Propose new value with strong preference for 0 and q/2 (and +-1 steps)
            u = rng.random()
            if old_v != 0 and u < 0.35:
                new_v = 0
            elif u < 0.55 and old_v != half:
                new_v = half
            elif u < 0.75:
                step = 1 if rng.random() < 0.5 else -1
                new_v = (old_v + step) % q
            else:
                new_v = int(rng.integers(q))
                if new_v == old_v:
                    new_v = (old_v + 1) % q
            if force_cubic and len(deg3_idx) > 0 and degs[j] == 3 and new_v == 0:
                if np.count_nonzero(C[r, deg3_idx]) <= 1:
                    continue

            dl = (new_v - old_v) % q
            f_new = (F[r] + dl * B[j]) % q
            errs = eval_cuts_c64(lut[f_new], shape, D, perms, eye64)
            e_new = float(np.dot(wts_arr, errs * errs)) / tot_cuts
            m_new = float(errs.max())
            dE = e_new - E[r]
            if dE <= 0.0 or rng.random() < math.exp(-dE / temps[r]):
                F[r] = f_new
                C[r, j] = new_v
                E[r] = e_new
                M_err[r] = m_new
                if m_new < best_merr - 1e-9 or (abs(m_new - best_merr) <= 1e-9 and e_new < best_e):
                    best_merr = m_new
                    best_e = e_new
                    best_c = C[r].copy()
            steps += 1
        if steps % (n_rep * 3) == 0:
            for r in range(n_rep - 1):
                db = (1.0 / temps[r] - 1.0 / temps[r + 1]) * (E[r + 1] - E[r])
                if db >= 0 or rng.random() < math.exp(db):
                    C[[r, r + 1]] = C[[r + 1, r]]
                    F[[r, r + 1]] = F[[r + 1, r]]
                    E[r], E[r + 1] = E[r + 1], E[r]
                    M_err[r], M_err[r + 1] = M_err[r + 1], M_err[r]

    f_best = (best_c @ B) % q
    psi_best = (np.exp(2j * np.pi * f_best / q) / math.sqrt(N)).reshape(shape)
    exact_m = P.metrics(psi_best)
    nnz2 = int(np.count_nonzero(best_c[deg2_idx])) if len(deg2_idx) else 0
    nnz3 = int(np.count_nonzero(best_c[deg3_idx])) if len(deg3_idx) else 0
    return exact_m["max_err"], exact_m["mean_err"], steps, nnz2, nnz3, psi_best


def main():
    from lib import inv3R
    from r3_a64 import sig
    cases = [
        (5, 2, 8, ["Z_5", "trivial"], 1.0, False),
        (6, 2, 8, ["Z_5_bord", "D_6", "trivial"], 1.5, False),
        (4, 3, 6, ["Z_4", "trivial"], 1.5, False),
        (4, 4, 8, ["D_4", "Z_4", "trivial"], 2.0, False),
        (6, 4, 8, ["Z_5_bord", "D_6", "Z_6", "trivial"], 3.0, False),
        (6, 4, 8, ["Z_5_bord", "Z_6", "trivial"], 3.0, True),
        (8, 4, 8, ["AGL(1,8)", "S4_PSL", "F21_PSL", "Z2x3_AGL", "Z_7_bord", "D_8", "Z_8"], 3.0, False),
    ]
    for n, d, q, gnames, b_s, fc in cases:
        P = Problem(n, d)
        mons = entangling_monomials(n, d)
        groups = extra_groups(n)
        print(f"\n=== ({n},{d}) q={q} force_cubic={fc} ===")
        for gn in gnames:
            if gn not in groups:
                continue
            G = groups[gn]
            orbs = monomial_orbits(mons, G)
            degs = np.array([len(mons[orb[0]]) for orb in orbs], dtype=np.int32)
            reps, wts = cut_orbits(P, G)
            B = build_basis_matrix(n, d, mons, orbs, q)
            merr, mean_e, steps, nnz2, nnz3, psi = run_sparse_pt(P, B, degs, reps, wts, q, b_s, seed=101, force_cubic=fc)
            extra = ""
            if (n, d) == (6, 4) and merr < 1e-6:
                v = inv3R(psi, (0, 1, 2, 3), sig).real * 4096
                extra = f"  inv3R={v:.4f}"
            print(f"  {gn:10s} |G|={len(G):3d} K={len(orbs):3d} cuts={len(reps):2d} steps={steps:5d} nnz=({nnz2},{nnz3}) max_err={merr:.4e} mean={mean_e:.4e}{extra}", flush=True)


if __name__ == "__main__":
    main()

"""Test 5 for r5s3: log(1 + err^2) energy in discrete PT across all validation (n,d), non-hexacode (6,4), and (8,4)."""
from __future__ import annotations
import math, sys, time
import numpy as np

sys.path.insert(0, ".")
sys.path.insert(0, "analysis")
from engine.core import Problem
from r5s3_diag import closure, entangling_monomials, monomial_orbits, cut_orbits
from r5s3_pt_test import build_basis_matrix, eval_cuts_c64
from r5s3_pt_test2 import extra_groups


def mon_degree(m, is_pow2: bool) -> int:
    if is_pow2:
        return len(m)
    return sum(p for _, p in m)


def eval_log_early_abort(psi_c64, shape, D, perms, wts_arr, eye64, order, e_thresh):
    """Exact early-abort on weighted mean log(1 + err^2)."""
    psi_t = psi_c64.reshape(shape)
    tot_w = float(wts_arr.sum())
    limit = e_thresh * tot_w
    acc = 0.0
    merr = 0.0
    inv_D = 1.0 / D
    errs = np.empty(len(perms), dtype=np.float64)
    for idx in order:
        M = psi_t.transpose(perms[idx]).reshape(D, -1)
        G = D * (M @ M.conj().T) - eye64
        e2 = float(np.vdot(G, G).real) * inv_D
        errs[idx] = math.sqrt(max(e2, 0.0))
        if errs[idx] > merr:
            merr = errs[idx]
        acc += wts_arr[idx] * math.log1p(max(e2, 0.0))
        if acc > limit:
            return None
    return acc / tot_w, merr, errs


def run_log_pt(P: Problem, B: np.ndarray, degs: np.ndarray, reps, wts, q: int,
               budget_s: float, seed: int = 0, n_rep: int = 8, cubic_prob: float = 0.30,
               force_cubic: bool = False):
    rng = np.random.default_rng(seed)
    K, N = B.shape
    D, d = P.D, P.d
    shape = P.shape
    perms = [P.cuts[i][0] + P.cuts[i][1] for i in reps]
    wts_arr = np.array(wts, dtype=np.float64)
    tot_w = float(wts_arr.sum())
    eye64 = np.eye(D, dtype=np.complex64)
    lut = (np.exp(2j * np.pi * np.arange(q) / q) / math.sqrt(N)).astype(np.complex64)

    deg2_idx = np.flatnonzero(degs == 2)
    deg3_idx = np.flatnonzero(degs == 3)

    # Exact graph-state phase subgroup: for pow2 d, Z_2 = {q//2}; for prime/odd d, {q//d, 2q//d, ...}
    is_pow2 = (d & (d - 1)) == 0
    if is_pow2:
        graph_nz = np.array([q // 2], dtype=np.int16)
    else:
        step = q // math.gcd(q, d)
        graph_nz = np.arange(step, q, step, dtype=np.int16)

    temps = np.geomspace(1e-3, 0.35, n_rep)
    C = np.zeros((n_rep, K), dtype=np.int16)
    for r in range(n_rep):
        if len(deg2_idx) > 0:
            p2 = rng.uniform(0.25, 0.65)
            m2 = rng.random(len(deg2_idx)) < p2
            if r < n_rep // 2 or rng.random() < 0.5:
                C[r, deg2_idx[m2]] = rng.choice(graph_nz, size=int(m2.sum()))
            else:
                C[r, deg2_idx[m2]] = rng.integers(1, q, size=int(m2.sum()))
        if (force_cubic or r >= n_rep // 2) and len(deg3_idx) > 0 and cubic_prob > 0:
            p3 = min(0.15, 4.0 / max(len(deg3_idx), 1))
            m3 = rng.random(len(deg3_idx)) < p3
            if force_cubic and not m3.any():
                m3[rng.integers(len(deg3_idx))] = True
            C[r, deg3_idx[m3]] = rng.integers(1, q, size=int(m3.sum()))

    F = (C @ B) % q
    E = np.empty(n_rep, dtype=np.float64)
    M_err = np.empty(n_rep, dtype=np.float64)
    Orders = [np.arange(len(perms)) for _ in range(n_rep)]
    for r in range(n_rep):
        errs = eval_cuts_c64(lut[F[r]], shape, D, perms, eye64)
        E[r] = float(np.dot(wts_arr, np.log1p(errs * errs))) / tot_w
        M_err[r] = float(errs.max())
        Orders[r] = np.argsort(-errs)

    best_idx = int(np.argmin(E))
    best_c = C[best_idx].copy()
    best_merr = float(M_err[best_idx])
    best_e = float(E[best_idx])
    t0 = time.perf_counter()
    steps = 0

    while time.perf_counter() - t0 < budget_s and best_merr > 1e-6:
        for r in range(n_rep):
            # Replicas 0..n_rep//2-1 strongly emphasize deg-2 + sparse deg-3; hotter replicas mix freely
            p_c = cubic_prob * (0.35 if r < n_rep // 2 else 1.2)
            use_deg3 = (len(deg3_idx) > 0) and (rng.random() < p_c)
            if use_deg3:
                nz3 = deg3_idx[C[r, deg3_idx] != 0]
                if len(nz3) > 0 and rng.random() < 0.55:
                    j = int(nz3[rng.integers(len(nz3))])
                else:
                    j = int(deg3_idx[rng.integers(len(deg3_idx))])
            elif len(deg2_idx) > 0:
                j = int(deg2_idx[rng.integers(len(deg2_idx))])
            else:
                j = int(rng.integers(K))

            old_v = int(C[r, j])
            u = rng.random()
            if old_v != 0 and u < 0.42:
                new_v = 0
            elif u < 0.78 and len(graph_nz) > 0 and (degs[j] == 2 or rng.random() < 0.5):
                new_v = int(graph_nz[rng.integers(len(graph_nz))])
                if new_v == old_v:
                    new_v = 0
            elif u < 0.90:
                new_v = (old_v + (1 if rng.random() < 0.5 else -1)) % q
            else:
                new_v = int(rng.integers(q))
                if new_v == old_v:
                    new_v = (old_v + 1) % q

            if force_cubic and len(deg3_idx) > 0 and degs[j] == 3 and new_v == 0:
                if np.count_nonzero(C[r, deg3_idx]) <= 1:
                    continue

            dl = (new_v - old_v) % q
            f_new = (F[r] + dl * B[j]) % q

            u_acc = max(rng.random(), 1e-15)
            e_thresh = E[r] - temps[r] * math.log(u_acc)
            res = eval_log_early_abort(lut[f_new], shape, D, perms, wts_arr, eye64, Orders[r], e_thresh)
            steps += 1
            if res is None:
                continue
            e_new, m_new, errs = res
            F[r] = f_new
            C[r, j] = new_v
            E[r] = e_new
            M_err[r] = m_new
            Orders[r] = np.argsort(-errs)
            if e_new < best_e - 1e-9 or (m_new < best_merr - 1e-6 and e_new <= best_e + 1e-4):
                best_e = min(best_e, e_new)
                best_merr = m_new
                best_c = C[r].copy()
        if steps % (n_rep * 3) == 0:
            for r in range(n_rep - 1):
                db = (1.0 / temps[r] - 1.0 / temps[r + 1]) * (E[r + 1] - E[r])
                if db >= 0 or rng.random() < math.exp(db):
                    C[[r, r + 1]] = C[[r + 1, r]]
                    F[[r, r + 1]] = F[[r + 1, r]]
                    E[r], E[r + 1] = E[r + 1], E[r]
                    M_err[r], M_err[r + 1] = M_err[r + 1], M_err[r]
                    Orders[r], Orders[r + 1] = Orders[r + 1], Orders[r]

    f_best = (best_c @ B) % q
    psi_best = (np.exp(2j * np.pi * f_best / q) / math.sqrt(N)).reshape(shape)
    exact_m = P.metrics(psi_best)
    nnz2 = int(np.count_nonzero(best_c[deg2_idx])) if len(deg2_idx) else 0
    nnz3 = int(np.count_nonzero(best_c[deg3_idx])) if len(deg3_idx) else 0
    return exact_m["max_err"], exact_m["mean_err"], best_e, steps, nnz2, nnz3, best_c, psi_best


def main():
    from lib import inv3R
    from r3_a64 import sig
    cases = [
        (4, 3, 6, ["trivial"], 2.0, 0.20, False),
        (5, 2, 8, ["Z_5", "trivial"], 1.5, 0.20, False),
        (6, 2, 8, ["Z_5_bord", "trivial"], 1.5, 0.20, False),
        (4, 4, 8, ["Z_4", "trivial"], 2.0, 0.20, False),
        (6, 4, 8, ["Z_5_bord", "Z_6", "trivial"], 5.0, 0.20, False),
        (6, 4, 8, ["Z_5_bord", "Z_6", "trivial"], 5.0, 0.50, True),
        (8, 4, 8, ["F21_PSL", "S4_PSL", "Z_7_bord", "Z_8"], 5.0, 0.25, False),
    ]
    for n, d, q, gnames, b_s, cp, fc in cases:
        P = Problem(n, d)
        is_pow2 = (d & (d - 1)) == 0
        mons = entangling_monomials(n, d)
        groups = extra_groups(n)
        print(f"\n=== ({n},{d}) q={q} force_cubic={fc} ===")
        for gn in gnames:
            if gn not in groups:
                continue
            G = groups[gn]
            orbs = monomial_orbits(mons, G)
            degs = np.array([mon_degree(mons[orb[0]], is_pow2) for orb in orbs], dtype=np.int32)
            reps, wts = cut_orbits(P, G)
            B = build_basis_matrix(n, d, mons, orbs, q)
            merr, mean_e, log_e, steps, nnz2, nnz3, c, psi = run_log_pt(
                P, B, degs, reps, wts, q, b_s, seed=123, cubic_prob=cp, force_cubic=fc)
            a4 = 2.0 * float(np.sum(P.cut_errors(psi) ** 2))
            extra = ""
            if (n, d) == (6, 4) and merr < 1e-6:
                v = inv3R(psi, (0, 1, 2, 3), sig).real * 4096
                extra = f"  inv3R={v:.4f}"
            print(f"  {gn:10s} K={len(orbs):3d} cuts={len(reps):2d} steps={steps:5d} nnz=({nnz2},{nnz3}) logE={log_e:.4f} max_err={merr:.3e} A4~={a4:.2f}{extra}", flush=True)


if __name__ == "__main__":
    main()

"""Quick experiment for r5s3: test discrete PT on cyclotomic cubic phase polynomials across (n,d) and symmetry groups."""
from __future__ import annotations
import math, sys, time
import numpy as np

sys.path.insert(0, ".")
sys.path.insert(0, "analysis")
from engine.core import Problem
from r5s3_diag import build_groups, entangling_monomials, monomial_orbits, cut_orbits


def build_groups_fixed(n: int):
    g = build_groups(n)
    if n >= 4:
        # Fix bordered cyclic generator: 0 fixed, 1..n-1 shifted by +1 mod (n-1)
        from r5s3_diag import closure
        g[f"Z_{n-1}_bord"] = closure([(0,) + tuple(1 + ((i + 1) % (n - 1)) for i in range(n - 1))], n)
    return g


def build_basis_matrix(n: int, d: int, mons, orbits, q: int):
    """Build (K, N) int16 basis matrix B where B[orb_idx, x] = sum_{m in orb} m(x) mod q."""
    N = d ** n
    idx = np.arange(N, dtype=np.int64)
    # Extract digits x[:, i] in 0..d-1
    coords = np.empty((n, N), dtype=np.int16)
    rem = idx
    for i in range(n - 1, -1, -1):
        coords[i] = rem % d
        rem = rem // d
    is_pow2 = (d & (d - 1)) == 0
    if is_pow2:
        r = int(round(math.log2(d)))
        feats = {(i, b): ((coords[i] >> b) & 1).astype(np.int16) for i in range(n) for b in range(r)}
    else:
        feats = {}
        for i in range(n):
            feats[(i, 1)] = coords[i]
            feats[(i, 2)] = (coords[i] * coords[i]) % d

    K = len(orbits)
    B = np.zeros((K, N), dtype=np.int16)
    for k_idx, orb in enumerate(orbits):
        acc = np.zeros(N, dtype=np.int16)
        for m_idx in orb:
            m = mons[m_idx]
            prod = feats[m[0]].copy()
            for var in m[1:]:
                prod *= feats[var]
            acc += prod
        B[k_idx] = acc % q
    return B


def eval_cuts_c64(psi_c64, shape, D, perms, eye64):
    psi_t = psi_c64.reshape(shape)
    errs = np.empty(len(perms), dtype=np.float64)
    inv_sD = 1.0 / math.sqrt(D)
    for i, p in enumerate(perms):
        M = psi_t.transpose(p).reshape(D, -1)
        G = D * (M @ M.conj().T) - eye64
        errs[i] = float(np.linalg.norm(G)) * inv_sD
    return errs


def run_discrete_pt(P: Problem, B: np.ndarray, reps, wts, q: int, budget_s: float, seed: int = 0, n_rep: int = 6):
    rng = np.random.default_rng(seed)
    K, N = B.shape
    D = P.D
    shape = P.shape
    perms = [P.cuts[i][0] + P.cuts[i][1] for i in reps]
    wts_arr = np.array(wts, dtype=np.float64)
    tot_cuts = float(wts_arr.sum())
    eye64 = np.eye(D, dtype=np.complex64)
    lut = (np.exp(2j * np.pi * np.arange(q) / q) / math.sqrt(N)).astype(np.complex64)

    temps = np.geomspace(0.005, 0.35, n_rep)
    # Initialize random discrete polynomials
    C = rng.integers(0, q, size=(n_rep, K), dtype=np.int16)
    F = (C @ B) % q  # (n_rep, N)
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
    while time.perf_counter() - t0 < budget_s and best_merr > 1e-6:
        for r in range(n_rep):
            # Propose 1 or 2 coordinate changes
            n_flip = 1 if rng.random() < 0.8 else min(2, K)
            js = rng.choice(K, size=n_flip, replace=False)
            deltas = rng.integers(1, q, size=n_flip, dtype=np.int16)
            f_new = F[r].copy()
            for j, dl in zip(js, deltas):
                f_new = (f_new + dl * B[j]) % q
            errs = eval_cuts_c64(lut[f_new], shape, D, perms, eye64)
            e_new = float(np.dot(wts_arr, errs * errs)) / tot_cuts
            m_new = float(errs.max())
            dE = e_new - E[r]
            if dE <= 0.0 or rng.random() < math.exp(-dE / temps[r]):
                F[r] = f_new
                C[r, js] = (C[r, js] + deltas) % q
                E[r] = e_new
                M_err[r] = m_new
                if m_new < best_merr - 1e-9 or (abs(m_new - best_merr) <= 1e-9 and e_new < best_e):
                    best_merr = m_new
                    best_e = e_new
                    best_c = C[r].copy()
            steps += 1
        # Replica exchange
        if steps % (n_rep * 2) == 0:
            for r in range(n_rep - 1):
                db = (1.0 / temps[r] - 1.0 / temps[r + 1]) * (E[r + 1] - E[r])
                if db >= 0 or rng.random() < math.exp(db):
                    C[[r, r + 1]] = C[[r + 1, r]]
                    F[[r, r + 1]] = F[[r + 1, r]]
                    E[r], E[r + 1] = E[r + 1], E[r]
                    M_err[r], M_err[r + 1] = M_err[r + 1], M_err[r]
    # Exact double-precision check
    f_best = (best_c @ B) % q
    psi_best = (np.exp(2j * np.pi * f_best / q) / math.sqrt(N)).reshape(shape)
    exact_m = P.metrics(psi_best)
    return exact_m["max_err"], exact_m["mean_err"], steps, best_c, psi_best


def main():
    from lib import inv3R
    from r3_a64 import sig
    cases = [
        (5, 2, 8, ["PSL(2,4)", "Z_5", "trivial"], 1.0),
        (6, 2, 8, ["PSL(2,5)", "Z_6", "Z_5_bord", "trivial"], 1.0),
        (4, 3, 6, ["PSL(2,3)", "Z_4", "trivial"], 1.0),
        (4, 4, 8, ["PSL(2,3)", "D_4", "Z_4", "trivial"], 2.0),
        (6, 4, 8, ["PSL(2,5)", "D_6", "Z_6", "Z_5_bord", "trivial"], 3.0),
        (8, 4, 8, ["PSL(2,7)", "AGL(1,8)", "D_8", "Z_8", "Z_7_bord"], 4.0),
    ]
    for n, d, q, gnames, b_s in cases:
        P = Problem(n, d)
        mons = entangling_monomials(n, d)
        groups = build_groups_fixed(n)
        print(f"\n=== ({n},{d}) q={q} ===")
        for gn in gnames:
            if gn not in groups:
                continue
            G = groups[gn]
            orbs = monomial_orbits(mons, G)
            reps, wts = cut_orbits(P, G)
            B = build_basis_matrix(n, d, mons, orbs, q)
            merr, mean_e, steps, c, psi = run_discrete_pt(P, B, reps, wts, q, b_s, seed=42)
            extra = ""
            if (n, d) == (6, 4) and merr < 1e-6:
                v = inv3R(psi, (0, 1, 2, 3), sig).real * 4096
                # Check if cubic terms are nonzero
                extra = f"  inv3R={v:.4f}"
            print(f"  {gn:10s} K={len(orbs):3d} cuts={len(reps):2d} steps={steps:5d}  max_err={merr:.4e} mean={mean_e:.4e}{extra}", flush=True)


if __name__ == "__main__":
    main()

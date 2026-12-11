"""Post-run analysis for r5s3: (8,4) and (8,5) trajectory stats + non-hexacode (6,4) cyclotomic phase state verification."""
from __future__ import annotations
import json, math, sys, time
import numpy as np

sys.path.insert(0, ".")
sys.path.insert(0, "analysis")
from engine.core import Problem
from lib import inv3R
from r3_a64 import sig
from r5s3_diag import entangling_monomials, monomial_orbits, cut_orbits
from r5s3_pt_test import build_basis_matrix
from r5s3_pt_test2 import extra_groups
from r5s3_log_pt_test import mon_degree, run_log_pt


def summarize_traj(path: str, n: int, d: int):
    pts = [json.loads(l) for l in open(path)]
    print(f"\n=== {path} ({len(pts)} pts) ===")
    by_rp = {}
    for p in pts:
        k = (p.get("restart"), p.get("phase"))
        by_rp.setdefault(k, []).append(p)
    for (r, ph), arr in by_rp.items():
        ms = [x["max_err"] for x in arr if x.get("max_err") is not None]
        a4s = [x["A4_proxy"] for x in arr if x.get("A4_proxy") is not None]
        gns = [x["grad_norm"] for x in arr if x.get("grad_norm") is not None]
        st = arr[-1].get("steps")
        st_s = f"steps={st:4d}" if st is not None else "          "
        gn_s = f"gn={gns[-1]:.2e}" if gns else "gn=None   "
        a4_s = f"A4={a4s[-1]:.2f}" if a4s else "A4=-"
        print(f"  r{r} {ph:20s} n={len(arr):2d} t=[{arr[0]['t']:5.1f},{arr[-1]['t']:5.1f}] {st_s} err:{ms[0]:.4f}->{ms[-1]:.4f} (min {min(ms):.4f}) {a4_s:9s} {gn_s}")


def main():
    P8 = Problem(8, 4)
    for s in (0, 1):
        summarize_traj(f"runs/20261210-005137_r5s3/traj_n8_d4_s{s}.jsonl", 8, 4)
        psi = np.load(f"runs/20261210-005137_r5s3/state_n8_d4_s{s}.npy")
        e = P8.cut_errors(psi)
        a4 = 2.0 * float(np.sum(e * e))
        amp_cv = float(np.std(np.abs(psi)) / np.mean(np.abs(psi)))
        print(f"  FINAL s{s}: max_err={e.max():.6f} min_err={e.min():.6f} mean_err={e.mean():.6f} 2*sum(e^2)={a4:.4f} |psi|_CV={amp_cv:.4f}")

    summarize_traj("runs/20261210-004108_r5s3_calibrate/traj_n8_d5_s0.jsonl", 8, 5)
    P85 = Problem(8, 5)
    psi85 = np.load("runs/20261210-004108_r5s3_calibrate/state_n8_d5_s0.npy")
    e85 = P85.cut_errors(psi85)
    print(f"  FINAL (8,5) s0: max_err={e85.max():.6f} mean_err={e85.mean():.6f} 2*sum(e^2)={2*np.sum(e85**2):.4f}")

    # Verify non-hexacode (6,4) exact Z_8 cyclotomic phase state from Z_5_bord
    print("\n=== Non-hexacode AME(6,4) exact Z_8 cyclotomic phase state verification ===")
    P6 = Problem(6, 4)
    mons6 = entangling_monomials(6, 4)
    G6 = extra_groups(6)["Z_5_bord"]
    orbs6 = monomial_orbits(mons6, G6)
    degs6 = np.array([mon_degree(mons6[o[0]], True) for o in orbs6], dtype=np.int32)
    reps6, wts6 = cut_orbits(P6, G6)
    B6 = build_basis_matrix(6, 4, mons6, orbs6, 8)
    merr, _, _, steps, nnz2, nnz3, c6, psi6 = run_log_pt(P6, B6, degs6, reps6, wts6, 8, 3.0, seed=123, cubic_prob=0.2)
    v6 = inv3R(psi6, (0, 1, 2, 3), sig).real * 4096
    nz_orbs = [(i, int(c6[i]), mons6[orbs6[i][0]]) for i in range(len(c6)) if c6[i] != 0]
    e6 = P6.cut_errors(psi6)
    # Check 10 random party permutations for inv3R (hexacode = 16.0 for ALL 720 perms)
    rng = np.random.default_rng(0)
    vals = []
    for _ in range(12):
        perm = tuple(int(x) for x in rng.permutation(6))
        vals.append(round(float(inv3R(psi6.transpose(perm), (0, 1, 2, 3), sig).real * 4096), 4))
    print(f"  max_err={e6.max():.3e} (all 10 cuts <= {e6.max():.3e}), steps={steps}, nnz=({nnz2},{nnz3})")
    print(f"  inv3R={v6:.4f} (hexacode=16.0000 for all 720 perms); 12-perm sample={sorted(set(vals))}")
    print(f"  Active Z_5_bord orbits (idx, coeff mod 8, rep monomial): {nz_orbs}")
    # Also verify exactness in high-precision integer sum check: D*M*M^dag == I
    max_off = 0.0
    for S, Sc in P6.cuts:
        M = P6.flatten(psi6, (S, Sc))
        G = P6.D * (M @ M.conj().T) - np.eye(P6.D)
        max_off = max(max_off, float(np.max(np.abs(G))))
    print(f"  Max entrywise |64*M*M^dag - I| across all 10 cuts: {max_off:.3e}")

    # Test our validated strategies/r5s3.py directly on 4 extra (6,4) seeds (fast, <5s total) to check non-hexacode rate
    import strategies.r5s3 as r5s3
    print("\n=== Validated strategies/r5s3.py on 4 (6,4) seeds (budget 8s each) ===")
    for sd in (510, 511, 512, 513):
        t0 = time.perf_counter()
        psi = r5s3.search(P6, np.random.default_rng(sd), 8.0, lambda m: None)
        dt = time.perf_counter() - t0
        em = P6.metrics(psi)["max_err"]
        iv = inv3R(psi, (0, 1, 2, 3), sig).real * 4096 if em < 1e-8 else float("nan")
        print(f"  r5s3 (6,4) seed={sd}: dt={dt:.2f}s max_err={em:.2e} inv3R={iv:.4f}")


if __name__ == "__main__":
    main()

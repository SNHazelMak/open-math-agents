"""Quick check on (8,5) calibration and (8,4) discrete cubic PT -> continuous phase polish."""
from __future__ import annotations
import math, sys, time
import numpy as np

sys.path.insert(0, ".")
sys.path.insert(0, "analysis")
from engine.core import Problem
from r5s3_diag import entangling_monomials, monomial_orbits, cut_orbits
from r5s3_pt_test import build_basis_matrix
from r5s3_pt_test2 import extra_groups
from r5s3_log_pt_test import mon_degree, run_log_pt
from r5s3_polish_test import phase_lbfgs_tracked


def check_85():
    print("=== Checking AME(8,5) calibration in generic cyclotomic PT (q=10) ===", flush=True)
    P = Problem(8, 5)
    mons = entangling_monomials(8, 5)
    groups = extra_groups(8)
    for gn in ["Z_7_bord", "Z_8", "F21_PSL", "S4_PSL"]:
        G = groups[gn]
        orbs = monomial_orbits(mons, G)
        degs = np.array([mon_degree(mons[orb[0]], False) for orb in orbs], dtype=np.int32)
        reps, wts = cut_orbits(P, G)
        B = build_basis_matrix(8, 5, mons, orbs, 10)
        t0 = time.perf_counter()
        merr, mean_e, log_e, steps, nnz2, nnz3, c, psi = run_log_pt(
            P, B, degs, reps, wts, 10, budget_s=12.0, seed=42, n_rep=4, cubic_prob=0.15)
        dt = time.perf_counter() - t0
        print(f"  (8,5) {gn:10s} K={len(orbs):3d} (d2={int((degs==2).sum())}) cuts={len(reps)} steps={steps:4d} dt={dt:.1f}s nnz=({nnz2},{nnz3}) logE={log_e:.4f} max_err={merr:.3e}", flush=True)
        if merr < 1e-6:
            break


def check_84_pipeline():
    print("\n=== Checking AME(8,4) discrete PT -> continuous phase polish (q=8) ===", flush=True)
    P = Problem(8, 4)
    mons = entangling_monomials(8, 4)
    groups = extra_groups(8)
    for gn in ["Z_8", "Z_7_bord", "S4_PSL"]:
        G = groups[gn]
        orbs = monomial_orbits(mons, G)
        degs = np.array([mon_degree(mons[orb[0]], True) for orb in orbs], dtype=np.int32)
        reps, wts = cut_orbits(P, G)
        B = build_basis_matrix(8, 4, mons, orbs, 8)
        merr, mean_e, log_e, steps, nnz2, nnz3, c, psi = run_log_pt(
            P, B, degs, reps, wts, 8, budget_s=8.0, seed=42, n_rep=6, cubic_prob=0.25)
        a4_0 = 2.0 * float(np.sum(P.cut_errors(psi) ** 2))
        print(f"  {gn:10s} PT: steps={steps} nnz=({nnz2},{nnz3}) logE={log_e:.4f} max_err={merr:.4f} A4~={a4_0:.2f}", flush=True)
        # Continuous polish on full phases with smooth-max tau=6
        th0 = np.angle(psi.ravel())
        # Add tiny random phase kick (0.08 rad) to break discrete symmetry / escape saddle
        rng = np.random.default_rng(7)
        th_k = th0 + rng.normal(0, 0.08, size=th0.shape)
        psi_p, _ = phase_lbfgs_tracked(P, th_k, budget_s=12.0, tau=6.0)
        mp = P.metrics(psi_p)
        a4_p = 2.0 * float(np.sum(P.cut_errors(psi_p) ** 2))
        print(f"    -> phase L-BFGS (tau=6, 12s): max_err={mp['max_err']:.4f} mean={mp['mean_err']:.4f} A4~={a4_p:.2f}", flush=True)


if __name__ == "__main__":
    check_85()
    check_84_pipeline()

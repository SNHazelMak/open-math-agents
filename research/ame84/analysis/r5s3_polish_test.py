"""Test 3 for r5s3: improved discrete PT + continuous phase/cubic polish + non-hexacode (6,4) check + (8,4) twisted groups."""
from __future__ import annotations
import math, sys, time
import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, ".")
sys.path.insert(0, "analysis")
from engine.core import Problem
from r5s3_diag import closure, entangling_monomials, monomial_orbits, cut_orbits
from r5s3_pt_test import build_basis_matrix, eval_cuts_c64
from r5s3_pt_test2 import extra_groups


def phase_lbfgs(P: Problem, theta0: np.ndarray, budget_s: float, tau: float = 0.0, reps=None, wts=None):
    """L-BFGS on full-support phase state psi = exp(i * theta) / sqrt(N)."""
    D, shape = P.D, P.shape
    N = int(np.prod(shape))
    inv_sN = 1.0 / math.sqrt(N)
    if reps is None:
        reps = list(range(len(P.cuts)))
        wts = [1] * len(P.cuts)
    perms = [P.cuts[i][0] + P.cuts[i][1] for i in reps]
    invs = [list(np.argsort(p)) for p in perms]
    wts_arr = np.array(wts, dtype=np.float64)
    tot_w = float(wts_arr.sum())
    eye = np.eye(D)
    t_end = time.perf_counter() + budget_s

    def fg(th):
        z = np.exp(1j * th) * inv_sN
        psi = z.reshape(shape)
        es = np.empty(len(perms))
        gs = []
        for idx, (p, ip) in enumerate(zip(perms, invs)):
            M = psi.transpose(p).reshape(D, -1)
            A = D * (M @ M.conj().T) - eye
            es[idx] = float(np.vdot(A, A).real) / D  # = err^2
            g_c = (4.0 * (A @ M)).reshape(shape).transpose(ip).ravel()
            gs.append(g_c)
        if tau <= 0.0:
            f = float(np.dot(wts_arr, es)) / tot_w
            g_tot = np.zeros(N, dtype=complex)
            for w, g_c in zip(wts_arr, gs):
                g_tot += (w / tot_w) * g_c
        else:
            # Smooth-max over err^2 + 0.15 * mean(err^2)
            mx = float(es.max())
            ex = wts_arr * np.exp(tau * (es - mx))
            Z = float(ex.sum())
            f = (mx + math.log(Z / tot_w) / tau) + 0.15 * float(np.dot(wts_arr, es)) / tot_w
            w_eff = ex / Z + 0.15 * (wts_arr / tot_w)
            g_tot = np.zeros(N, dtype=complex)
            for w, g_c in zip(w_eff, gs):
                g_tot += w * g_c
        # d/d(th) Re(psi) -> g_th = -Im(conj(g_tot) * z)
        g_th = -np.imag(np.conj(g_tot) * z)
        return f, g_th

    best_th = theta0.copy()
    best_f = float("inf")

    def cb(xk):
        if time.perf_counter() >= t_end:
            raise StopIteration

    try:
        res = minimize(fg, theta0, jac=True, method="L-BFGS-B", callback=cb,
                       options={"maxiter": 400, "maxcor": 25, "gtol": 1e-13, "ftol": 1e-16})
        th_out = res.x
    except StopIteration:
        th_out = theta0  # will track below if needed
    # Better: wrap fg to track best x
    return th_out


def phase_lbfgs_tracked(P: Problem, theta0: np.ndarray, budget_s: float, tau: float = 0.0,
                        B_proj: np.ndarray | None = None, reps=None, wts=None):
    """Tracked L-BFGS on either cubic coeffs alpha (if B_proj given) or full phases theta."""
    D, shape = P.D, P.shape
    N = int(np.prod(shape))
    inv_sN = 1.0 / math.sqrt(N)
    if reps is None:
        reps = list(range(len(P.cuts)))
        wts = [1] * len(P.cuts)
    perms = [P.cuts[i][0] + P.cuts[i][1] for i in reps]
    invs = [list(np.argsort(p)) for p in perms]
    wts_arr = np.array(wts, dtype=np.float64)
    tot_w = float(wts_arr.sum())
    eye = np.eye(D)
    t_end = time.perf_counter() + budget_s
    best = [float("inf"), theta0.copy()]

    def fg(x):
        th = (x @ B_proj) if B_proj is not None else x
        z = np.exp(1j * th) * inv_sN
        psi = z.reshape(shape)
        es = np.empty(len(perms))
        gs = []
        for idx, (p, ip) in enumerate(zip(perms, invs)):
            M = psi.transpose(p).reshape(D, -1)
            A = D * (M @ M.conj().T) - eye
            es[idx] = float(np.vdot(A, A).real) / D
            gs.append((4.0 * (A @ M)).reshape(shape).transpose(ip).ravel())
        merr = math.sqrt(max(float(es.max()), 0.0))
        if merr < best[0]:
            best[0] = merr
            best[1] = x.copy()
        if tau <= 0.0:
            f = float(np.dot(wts_arr, es)) / tot_w
            w_eff = wts_arr / tot_w
        else:
            mx = float(es.max())
            ex = wts_arr * np.exp(tau * (es - mx))
            Z = float(ex.sum())
            f = (mx + math.log(Z / tot_w) / tau) + 0.1 * float(np.dot(wts_arr, es)) / tot_w
            w_eff = ex / Z + 0.1 * (wts_arr / tot_w)
        g_tot = np.zeros(N, dtype=complex)
        for w, g_c in zip(w_eff, gs):
            g_tot += w * g_c
        g_th = -np.imag(np.conj(g_tot) * z)
        if B_proj is not None:
            g_out = B_proj @ g_th
        else:
            g_out = g_th
        return f, g_out

    def cb(_):
        if time.perf_counter() >= t_end or best[0] < 1e-13:
            raise StopIteration

    try:
        minimize(fg, theta0, jac=True, method="L-BFGS-B", callback=cb,
                 options={"maxiter": 600, "maxcor": 25, "gtol": 1e-13, "ftol": 1e-16})
    except StopIteration:
        pass
    th_best = (best[1] @ B_proj) if B_proj is not None else best[1]
    psi = (np.exp(1j * th_best) * inv_sN).reshape(shape)
    return psi, best[0]


def main():
    from lib import inv3R
    from r3_a64 import sig
    rng = np.random.default_rng(7)

    # Test 1: Continuous cubic-phase L-BFGS -> full phase L-BFGS from random discrete cubic seeds!
    for n, d, q in [(4, 3, 6), (4, 4, 8), (6, 4, 8), (6, 4, 16), (8, 4, 8)]:
        P = Problem(n, d)
        mons = entangling_monomials(n, d)
        groups = extra_groups(n)
        print(f"\n=== ({n},{d}) q={q} ===")
        glist = ["trivial"] if n <= 6 else ["AGL(1,8)", "F21_PSL", "S4_PSL", "Z_7_bord", "Z_8", "trivial"]
        if (n, d) == (6, 4):
            glist = ["Z_5_bord", "Z_6", "trivial"]
        for gn in glist:
            if gn not in groups:
                continue
            G = groups[gn]
            orbs = monomial_orbits(mons, G)
            reps, wts = cut_orbits(P, G)
            B_int = build_basis_matrix(n, d, mons, orbs, q)
            B_flt = B_int.astype(np.float64)
            K, N = B_int.shape
            # Start from random discrete cyclotomic cubic coeffs (no seed!)
            c0 = rng.integers(0, q, size=K)
            # Make sparse (50% zeros) so not trapped in dense random plateau
            c0[rng.random(K) < 0.5] = 0
            alpha0 = c0 * (2.0 * math.pi / q)
            psi0 = (np.exp(1j * (alpha0 @ B_flt)) / math.sqrt(N)).reshape(P.shape)
            err0 = P.metrics(psi0)["max_err"]

            # Stage A: continuous cubic coeff polish
            b_cub = 2.0 if n <= 6 else 4.0
            psi_c, _ = phase_lbfgs_tracked(P, alpha0, b_cub, tau=0.0, B_proj=B_flt, reps=reps, wts=wts)
            mc = P.metrics(psi_c)
            # Stage B: full-support phase polish (all N phases)
            th_c = np.angle(psi_c.ravel())
            b_ph = 3.0 if n <= 6 else 8.0
            psi_p, _ = phase_lbfgs_tracked(P, th_c, b_ph, tau=0.0)
            mp = P.metrics(psi_p)
            extra = ""
            if (n, d) == (6, 4) and mp["max_err"] < 1e-6:
                v = inv3R(psi_p, (0, 1, 2, 3), sig).real * 4096
                extra = f"  inv3R={v:.4f}"
            a4 = 2.0 * float(np.sum(P.cut_errors(psi_p) ** 2))
            print(f"  {gn:10s} K={K:3d} start={err0:.3f} -> cubic={mc['max_err']:.3e} -> phase={mp['max_err']:.3e} A4~={a4:.2f}{extra}", flush=True)


if __name__ == "__main__":
    main()

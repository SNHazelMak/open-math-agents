"""Quick experiment: (1) inspect (6,4) inv3R=10.75 + cubic (6,4); (2) test (8,4) cubic PT (minimax) + continuous polish."""
from __future__ import annotations
import math, sys, time
import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, ".")
sys.path.insert(0, "analysis")
from engine.core import Problem
from r5s3_diag import entangling_monomials, monomial_orbits, cut_orbits
from r5s3_pt_test import build_basis_matrix, eval_cuts_c64
from r5s3_pt_test2 import extra_groups
from r5s3_log_pt_test import mon_degree, run_log_pt


def f2_rank(M: np.ndarray) -> int:
    """Fast Gaussian elimination rank of a small binary matrix over GF(2)."""
    A = M.copy().astype(np.uint8) & 1
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if A[i, c]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        for i in range(r + 1, rows):
            if A[i, c]:
                A[i] ^= A[r]
        r += 1
        if r == rows:
            break
    return r


def fast_quad_pt_f2(P: Problem, n: int, d: int, budget_s: float = 2.0, seed: int = 0):
    """Find a low-defect F2 quadratic phase state on 2n bits (exact rank identity) for testing cubic escape."""
    assert d == 4
    rng = np.random.default_rng(seed)
    m = 2 * n
    # Entangling bit-pairs (different parties)
    pairs = [(2 * i + u, 2 * j + v) for i in range(n) for j in range(i + 1, n) for u in range(2) for v in range(2)]
    cut_masks = [([2 * s + u for s in S for u in range(2)], [2 * s + u for s in Sc for u in range(2)]) for S, Sc in P.cuts]
    A = np.zeros((m, m), dtype=np.uint8)
    for a, b in pairs:
        if rng.random() < 0.5:
            A[a, b] = A[b, a] = 1

    def score(mat):
        tot = 0
        bad = 0
        for r_idx, c_idx in cut_masks:
            rk = f2_rank(mat[np.ix_(r_idx, c_idx)])
            df = len(r_idx) - rk
            tot += df
            if df > 0:
                bad += 1
        return tot, bad

    cur_tot, cur_bad = score(A)
    best_A = A.copy()
    best_tot, best_bad = cur_tot, cur_bad
    t0 = time.perf_counter()
    steps = 0
    T = 0.3
    while time.perf_counter() - t0 < budget_s and best_tot > 0:
        a, b = pairs[int(rng.integers(len(pairs)))]
        A[a, b] ^= 1
        A[b, a] ^= 1
        nt, nb = score(A)
        dE = (nt - cur_tot) + 0.5 * (nb - cur_bad)
        if dE <= 0 or rng.random() < math.exp(-dE / max(T, 0.05)):
            cur_tot, cur_bad = nt, nb
            if (nt, nb) < (best_tot, best_bad):
                best_tot, best_bad = nt, nb
                best_A = A.copy()
        else:
            A[a, b] ^= 1
            A[b, a] ^= 1
        steps += 1
        T = max(0.05, 0.4 * (1.0 - (time.perf_counter() - t0) / budget_s))
    return best_A, best_tot, best_bad, steps


def full_complex_lbfgs(P: Problem, psi0: np.ndarray, budget_s: float, tau: float = 8.0):
    """Balanced smooth-max L-BFGS on full complex state sphere."""
    D, shape = P.D, P.shape
    N = int(np.prod(shape))
    perms = [S + Sc for S, Sc in P.cuts]
    invs = [list(np.argsort(p)) for p in perms]
    eye = np.eye(D)
    nc = len(perms)
    t_end = time.perf_counter() + budget_s
    x0 = np.concatenate([psi0.ravel().real, psi0.ravel().imag])
    best = [float("inf"), x0.copy()]

    def fg(x):
        nrm2 = float(x @ x)
        inv_n = 1.0 / math.sqrt(nrm2)
        u = x * inv_n
        psi = (u[:N] + 1j * u[N:]).reshape(shape)
        es = np.empty(nc)
        gs = []
        for idx, (p, ip) in enumerate(zip(perms, invs)):
            M = psi.transpose(p).reshape(D, -1)
            A = D * (M @ M.conj().T) - eye
            es[idx] = float(np.vdot(A, A).real) / D
            gs.append((4.0 * (A @ M)).reshape(shape).transpose(ip).ravel())
        merr = math.sqrt(max(float(es.max()), 0.0))
        if merr < best[0]:
            best[0] = merr
            best[1] = u.copy()
        mx = float(es.max())
        ex = np.exp(tau * (es - mx))
        Z = float(ex.sum())
        f = (mx + math.log(Z / nc) / tau) + 0.15 * float(es.mean())
        w_eff = ex / Z + 0.15 / nc
        g_c = np.zeros(N, dtype=complex)
        for w, gc in zip(w_eff, gs):
            g_c += w * gc
        gu = np.concatenate([g_c.real, g_c.imag])
        # Spherical projection
        gu = (gu - float(gu @ u) * u) * inv_n
        return f, gu

    def cb(_):
        if time.perf_counter() >= t_end or best[0] < 1e-13:
            raise StopIteration

    try:
        minimize(fg, x0, jac=True, method="L-BFGS-B", callback=cb,
                 options={"maxiter": 400, "maxcor": 25, "gtol": 1e-12, "ftol": 1e-16})
    except StopIteration:
        pass
    u = best[1]
    u /= np.linalg.norm(u)
    return (u[:N] + 1j * u[N:]).reshape(shape), best[0]


def main():
    from lib import inv3R
    from r3_a64 import sig
    # 1. Inspect the (6,4) Z_5_bord hit
    P6 = Problem(6, 4)
    mons6 = entangling_monomials(6, 4)
    G6 = extra_groups(6)["Z_5_bord"]
    orbs6 = monomial_orbits(mons6, G6)
    degs6 = np.array([mon_degree(mons6[o[0]], True) for o in orbs6], dtype=np.int32)
    reps6, wts6 = cut_orbits(P6, G6)
    B6 = build_basis_matrix(6, 4, mons6, orbs6, 8)
    merr, _, _, steps, nnz2, nnz3, c6, psi6 = run_log_pt(P6, B6, degs6, reps6, wts6, 8, 3.0, seed=123, cubic_prob=0.2)
    v6 = inv3R(psi6, (0, 1, 2, 3), sig).real * 4096
    nz_vals = sorted(set(int(x) for x in c6 if x != 0))
    print(f"(6,4) Z_5_bord: max_err={merr:.2e} nnz=({nnz2},{nnz3}) nz_vals={nz_vals} inv3R={v6:.4f}")

    # 2. Fast F2 quad on (8,4) -> then add cubic Z_8 / Z_16 PT -> then continuous phase & full-space polish!
    P8 = Problem(8, 4)
    A8, tot, bad, st = fast_quad_pt_f2(P8, 8, 4, budget_s=2.0, seed=0)
    print(f"\n(8,4) fast F2 quad PT (2s, {st} steps): rank_def_sum={tot}, bad_cuts={bad}/35")
    # Convert A8 to full phase vector f in Z_16
    N8 = 4 ** 8
    idx = np.arange(N8, dtype=np.int64)
    bits = np.empty((16, N8), dtype=np.int16)
    rem = idx
    for i in range(7, -1, -1):
        v = rem % 4
        rem = rem // 4
        bits[2 * i] = v & 1
        bits[2 * i + 1] = (v >> 1) & 1
    f_quad = np.zeros(N8, dtype=np.int16)
    for a in range(16):
        for b in range(a + 1, 16):
            if A8[a, b]:
                f_quad = (f_quad + 8 * (bits[a] * bits[b])) % 16
    psi_q = (np.exp(2j * np.pi * f_quad / 16) / math.sqrt(N8)).reshape(P8.shape)
    eq = P8.cut_errors(psi_q)
    print(f"  Exact tensor check: max_err={eq.max():.4f}, zero_cuts={(eq < 1e-10).sum()}/35, A4~={2*np.sum(eq**2):.2f}")

    # Now run discrete cubic Z_16 PT with minimax objective (max_err^2 + 0.2*mean(err^2)) starting from f_quad!
    rng = np.random.default_rng(1)
    mons8 = entangling_monomials(8, 4)
    deg3_mons = [m for m in mons8 if len(m) == 3]
    # Precompute bit indices for deg3_mons
    d3_bits = [(2 * s0 + b0, 2 * s1 + b1, 2 * s2 + b2) for (s0, b0), (s1, b1), (s2, b2) in deg3_mons]
    perms8 = [S + Sc for S, Sc in P8.cuts]
    eye64 = np.eye(256, dtype=np.complex64)
    lut16 = (np.exp(2j * np.pi * np.arange(16) / 16) / math.sqrt(N8)).astype(np.complex64)

    f_cur = f_quad.copy()
    errs_cur = eval_cuts_c64(lut16[f_cur], P8.shape, 256, perms8, eye64)
    E_cur = float(errs_cur.max() ** 2 + 0.25 * np.mean(errs_cur ** 2))
    best_f = f_cur.copy()
    best_merr = float(errs_cur.max())
    t0 = time.perf_counter()
    c_steps = 0
    while time.perf_counter() - t0 < 8.0:
        # Propose adding 1-4 cubic monomials in Z_16
        k_add = int(rng.integers(1, 5))
        f_new = f_cur.copy()
        for _ in range(k_add):
            b0, b1, b2 = d3_bits[int(rng.integers(len(d3_bits)))]
            dl = int(rng.integers(1, 16))
            mask = (bits[b0] & bits[b1] & bits[b2]).astype(bool)
            f_new[mask] = (f_new[mask] + dl) & 15
        errs_new = eval_cuts_c64(lut16[f_new], P8.shape, 256, perms8, eye64)
        E_new = float(errs_new.max() ** 2 + 0.25 * np.mean(errs_new ** 2))
        if E_new < E_cur or rng.random() < math.exp(-(E_new - E_cur) / 0.15):
            f_cur, errs_cur, E_cur = f_new, errs_new, E_new
            if float(errs_new.max()) < best_merr:
                best_merr = float(errs_new.max())
                best_f = f_new.copy()
        c_steps += 1
    psi_c = (np.exp(2j * np.pi * best_f / 16) / math.sqrt(N8)).reshape(P8.shape)
    ec = P8.cut_errors(psi_c)
    print(f"  After 8s cubic Z_16 minimax PT ({c_steps} steps): max_err={ec.max():.4f}, mean={ec.mean():.4f}, A4~={2*np.sum(ec**2):.2f}", flush=True)

    # Now polish psi_c in full-space balanced smooth-max L-BFGS for 15s!
    psi_pol, _ = full_complex_lbfgs(P8, psi_c, budget_s=15.0, tau=8.0)
    ep = P8.cut_errors(psi_pol)
    print(f"  After 15s full-space smooth-max L-BFGS (tau=8): max_err={ep.max():.4f}, mean={ep.mean():.4f}, A4~={2*np.sum(ep**2):.2f}", flush=True)


if __name__ == "__main__":
    main()

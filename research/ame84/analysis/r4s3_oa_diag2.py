"""Diagnostic 2 for r4s3: test non-linear index-d OA-PT with singleton-overlap penalty on (4,4), (6,4), (8,4)."""
import itertools
import os
import sys
import time

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from engine.core import Problem
from strategies.r1s2 import _make


def count_oa_and_sing(problem, W):
    n, d, k, D = problem.n, problem.d, problem.k, problem.D
    lam = len(W) // D
    pows = d ** np.arange(k - 1, -1, -1, dtype=np.int32)
    e_oa = 0
    for s in itertools.combinations(range(n), k):
        v = W[:, s] @ pows
        c = np.bincount(v, minlength=D)
        e_oa += int(np.sum((c - lam) ** 2))
    tot_sing = 0
    for S, Sc in problem.cuts:
        x = W[:, S] @ (d ** np.arange(len(S) - 1, -1, -1, dtype=np.int32))
        y = W[:, Sc] @ (d ** np.arange(len(Sc) - 1, -1, -1, dtype=np.int32))
        # Sparse count of row-pair overlaps per cut
        order = np.argsort(y, kind="stable")
        ys = y[order]
        xs = x[order]
        brk = np.flatnonzero(np.diff(ys)) + 1
        starts = np.concatenate([[0], brk])
        ends = np.concatenate([brk, [len(ys)]])
        B = np.zeros((D, D), dtype=np.int32)
        for st, en in zip(starts, ends):
            if en - st > 1:
                g = xs[st:en]
                for a in range(len(g)):
                    for b in range(a + 1, len(g)):
                        B[g[a], g[b]] += 1
        tot_sing += int(np.sum(B == 1))
    return e_oa, tot_sing


def sa_oa_plus_sing(problem, rng, budget_s=2.0, w_sing=2.0, use_sing=True):
    """Single-chain fast incremental SA/PT on M = d^(k+1) table minimizing E_OA + w_sing * E_sing."""
    t0 = time.time()
    n, d, k, D = problem.n, problem.d, problem.k, problem.D
    lam = d
    M = lam * D
    n_fixed = min(k + 1, n)
    n_free = n - n_fixed
    base = np.array(np.unravel_index(np.arange(M, dtype=np.int32), (d,) * n_fixed)).T
    W = np.empty((M, n), dtype=np.int32)
    W[:, :n_fixed] = base
    bal = np.repeat(np.arange(d, dtype=np.int32), M // d)
    for c in range(n_fixed, n):
        W[:, c] = rng.permutation(bal)

    all_subs = [s for s in itertools.combinations(range(n), k) if any(c >= n_fixed for c in s)]
    pows = d ** np.arange(k - 1, -1, -1, dtype=np.int32)
    col_subs = {}
    col_wts = {}
    for c in range(n_fixed, n):
        cs, cw = [], []
        for si, s in enumerate(all_subs):
            if c in s:
                cs.append(si)
                cw.append(int(pows[s.index(c)]))
        col_subs[c] = np.array(cs, dtype=np.int32)
        col_wts[c] = np.array(cw, dtype=np.int32)

    vals = np.empty((len(all_subs), M), dtype=np.int32)
    cnts = np.zeros((len(all_subs), D), dtype=np.int32)
    e_oa = 0
    lam2D = lam * lam * D
    for si, s in enumerate(all_subs):
        v = W[:, s] @ pows
        vals[si] = v
        cnt = np.bincount(v, minlength=D)
        cnts[si] = cnt
        e_oa += int(np.sum(cnt * cnt) - lam2D)

    # Cuts info for incremental singleton tracking (only if use_sing)
    ncut = len(problem.cuts)
    if use_sing:
        cut_x = np.empty((ncut, M), dtype=np.int32)
        cut_y = np.empty((ncut, M), dtype=np.int32)
        cut_in_S = np.zeros((n, ncut), dtype=bool)
        cut_wt = np.zeros((n, ncut), dtype=np.int32)
        # C[ci, x1, x2] = # fibres containing both x1 and x2 (symmetric, diag ignored)
        C = np.zeros((ncut, D, D), dtype=np.int16)
        fibres = [[[] for _ in range(D)] for _ in range(ncut)]
        e_sing = 0
        for ci, (S, Sc) in enumerate(problem.cuts):
            pS = d ** np.arange(len(S) - 1, -1, -1, dtype=np.int32)
            pSc = d ** np.arange(len(Sc) - 1, -1, -1, dtype=np.int32)
            cut_x[ci] = W[:, S] @ pS
            cut_y[ci] = W[:, Sc] @ pSc
            for idx_s, col in enumerate(S):
                cut_in_S[col, ci] = True
                cut_wt[col, ci] = int(pS[idx_s])
            for idx_s, col in enumerate(Sc):
                cut_in_S[col, ci] = False
                cut_wt[col, ci] = int(pSc[idx_s])
            for r in range(M):
                fibres[ci][int(cut_y[ci, r])].append(r)
            for y in range(D):
                rows = fibres[ci][y]
                if len(rows) > 1:
                    xs = cut_x[ci, rows]
                    for a in range(len(xs)):
                        xa = xs[a]
                        for b in range(a + 1, len(xs)):
                            xb = xs[b]
                            if xa != xb:
                                C[ci, xa, xb] += 1
                                C[ci, xb, xa] += 1
            e_sing += int(np.sum(C[ci] == 1)) // 2
    else:
        e_sing = 0

    best_obj = e_oa + w_sing * e_sing
    best_W = W.copy()
    best_oa, best_sg = e_oa, e_sing
    steps = 0
    T0 = 4.0 * max(1, len(all_subs) // 4)
    T1 = 0.05

    while time.time() - t0 < budget_s:
        frac = min(1.0, (time.time() - t0) / budget_s)
        T = T0 * ((T1 / T0) ** frac)
        for _ in range(64):
            steps += 1
            c = n_fixed + (steps % n_free)
            r = int(rng.integers(M))
            old_v = int(W[r, c])
            new_v = (old_v + int(rng.integers(1, d))) % d
            dv = new_v - old_v

            subs = col_subs[c]
            wts = col_wts[c]
            a = vals[subs, r]
            ap = a + dv * wts
            d_oa = int(2 * (cnts[subs, ap] - cnts[subs, a]).sum() + 2 * len(subs))

            d_sing = 0
            if use_sing:
                # Compute delta singleton count across cuts
                for ci in range(ncut):
                    wt = int(cut_wt[c, ci])
                    inS = bool(cut_in_S[c, ci])
                    xo = int(cut_x[ci, r])
                    yo = int(cut_y[ci, r])
                    if inS:
                        xn = xo + dv * wt
                        # Other rows in fibre yo
                        for r2 in fibres[ci][yo]:
                            if r2 == r:
                                continue
                            x2 = int(cut_x[ci, r2])
                            if x2 != xo:
                                cv = int(C[ci, xo, x2])
                                if cv == 1:
                                    d_sing -= 1
                                elif cv == 2:
                                    d_sing += 1
                            if x2 != xn:
                                cv = int(C[ci, xn, x2])
                                if cv == 0:
                                    d_sing += 1
                                elif cv == 1:
                                    d_sing -= 1
                    else:
                        yn = yo + dv * wt
                        for r2 in fibres[ci][yo]:
                            if r2 == r:
                                continue
                            x2 = int(cut_x[ci, r2])
                            if x2 != xo:
                                cv = int(C[ci, xo, x2])
                                if cv == 1:
                                    d_sing -= 1
                                elif cv == 2:
                                    d_sing += 1
                        for r2 in fibres[ci][yn]:
                            x2 = int(cut_x[ci, r2])
                            if x2 != xo:
                                cv = int(C[ci, xo, x2])
                                if cv == 0:
                                    d_sing += 1
                                elif cv == 1:
                                    d_sing -= 1
            d_obj = d_oa + w_sing * d_sing
            if d_obj <= 0 or rng.random() < np.exp(-d_obj / T):
                W[r, c] = new_v
                vals[subs, r] = ap
                cnts[subs, a] -= 1
                cnts[subs, ap] += 1
                e_oa += d_oa
                if use_sing:
                    for ci in range(ncut):
                        wt = int(cut_wt[c, ci])
                        inS = bool(cut_in_S[c, ci])
                        xo = int(cut_x[ci, r])
                        yo = int(cut_y[ci, r])
                        if inS:
                            xn = xo + dv * wt
                            for r2 in fibres[ci][yo]:
                                if r2 == r:
                                    continue
                                x2 = int(cut_x[ci, r2])
                                if x2 != xo:
                                    C[ci, xo, x2] -= 1
                                    C[ci, x2, xo] -= 1
                                if x2 != xn:
                                    C[ci, xn, x2] += 1
                                    C[ci, x2, xn] += 1
                            cut_x[ci, r] = xn
                        else:
                            yn = yo + dv * wt
                            fibres[ci][yo].remove(r)
                            for r2 in fibres[ci][yo]:
                                x2 = int(cut_x[ci, r2])
                                if x2 != xo:
                                    C[ci, xo, x2] -= 1
                                    C[ci, x2, xo] -= 1
                            for r2 in fibres[ci][yn]:
                                x2 = int(cut_x[ci, r2])
                                if x2 != xo:
                                    C[ci, xo, x2] += 1
                                    C[ci, x2, xo] += 1
                            fibres[ci][yn].append(r)
                            cut_y[ci, r] = yn
                    e_sing += d_sing
                obj = e_oa + w_sing * e_sing
                if obj < best_obj:
                    best_obj = obj
                    best_W = W.copy()
                    best_oa, best_sg = e_oa, e_sing
                    if best_obj == 0:
                        return best_W, best_oa, best_sg, steps, time.time() - t0
    return best_W, best_oa, best_sg, steps, time.time() - t0


def test_case(n, d, sa_s, opt_s):
    prob = Problem(n, d)
    rng = np.random.default_rng(77)
    W, oa, sg, steps, dt = sa_oa_plus_sing(prob, rng, budget_s=sa_s, w_sing=2.0, use_sing=True)
    oa_v, sg_v = count_oa_and_sing(prob, W)
    print(f"({n},{d}) SA+sing: oa={oa} (chk {oa_v}), sing={sg} (chk {sg_v}), steps={steps} in {dt:.2f}s")
    # Check linearity: is W closed under any linear/XOR? Just check if rows form an affine subspace over F_d
    # Test phase-only optimization on W using r2s2's sparse evaluator (generalized)
    # Build Sparse evaluator allowing missing diagonals
    psi0 = np.zeros(prob.shape, dtype=complex)
    psi0[tuple(W.T)] = np.exp(1j * rng.uniform(0, 2 * np.pi, len(W))) / np.sqrt(len(W))
    N, to_c, to_r, fg, _, _ = _make(prob)
    t0 = time.time()
    st = {"x": to_r(psi0)}
    def cb(xk):
        st["x"] = xk.copy()
        if time.time() - t0 > opt_s:
            raise StopIteration
    try:
        res = minimize(fg, to_r(psi0), jac=True, method="L-BFGS-B", callback=cb, options={"maxiter": 400})
        xf = res.x
    except StopIteration:
        xf = st["x"]
    psi1 = to_c(xf)
    psi1 /= np.linalg.norm(psi1)
    e1 = prob.cut_errors(psi1)
    print(f"   full-space L-BFGS ({time.time()-t0:.2f}s): max_err={e1.max():.6g} A4={2*np.sum(e1**2):.4f}")


if __name__ == "__main__":
    t_all = time.time()
    test_case(4, 4, 1.0, 1.5)
    test_case(6, 4, 3.0, 2.5)
    print(f"Total time: {time.time() - t_all:.2f}s")

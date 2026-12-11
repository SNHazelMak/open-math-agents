"""Quick diagnostic for r4s3: benchmark index-d non-linear near-OA PT and phase/full-space L-BFGS on (6,4), (4,4), (8,4)."""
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


class IndexDOAPT:
    """Vectorized PT for index-d non-linear strength-k OA(d^(k+1), n, d, k) tables."""

    def __init__(self, problem, rng, n_reps=16):
        self.problem = problem
        self.n, self.d, self.k, self.D = problem.n, problem.d, problem.k, problem.D
        self.lam = self.d
        self.M = self.lam * self.D  # d^(k+1) rows
        self.n_fixed = min(self.k + 1, self.n)
        self.n_free = self.n - self.n_fixed
        self.R = n_reps
        self.rng = rng

        all_subs = [s for s in itertools.combinations(range(self.n), self.k)
                    if any(c >= self.n_fixed for c in s)]
        self.subs = all_subs
        self.n_sub = len(all_subs)
        self.pows = self.d ** np.arange(self.k - 1, -1, -1, dtype=np.int32)
        self.ar_d = np.arange(self.d, dtype=np.int32)

        self.col_subs = {}
        self.col_wts = {}
        for c in range(self.n_fixed, self.n):
            cs, cw = [], []
            for si, s in enumerate(all_subs):
                if c in s:
                    cs.append(si)
                    cw.append(int(self.pows[s.index(c)]))
            self.col_subs[c] = np.array(cs, dtype=np.int32)
            self.col_wts[c] = np.array(cw, dtype=np.int32)

        avg_m = float(np.mean([len(v) for v in self.col_subs.values()])) if self.col_subs else 1.0
        self.betas = 1.0 / np.geomspace(0.25, max(4.0, 2.0 * avg_m), self.R)

        base = np.array(np.unravel_index(np.arange(self.M, dtype=np.int32), (self.d,) * self.n_fixed)).T
        self.A = np.empty((self.R, self.M, self.n), dtype=np.int32)
        self.A[:, :, :self.n_fixed] = base[None, :, :]
        bal = np.repeat(np.arange(self.d, dtype=np.int32), self.M // self.d)
        for p in range(self.R):
            for c in range(self.n_fixed, self.n):
                self.A[p, :, c] = rng.permutation(bal)

        self.vals = np.empty((self.R, self.n_sub, self.M), dtype=np.int32)
        self.cnts = np.zeros((self.R, self.n_sub, self.D), dtype=np.int32)
        self.E = np.zeros(self.R, dtype=np.int64)
        for p in range(self.R):
            self._recompute_replica(p)
        self.best_E = int(self.E.min())
        self.best_A = self.A[int(np.argmin(self.E))].copy()

    def _recompute_replica(self, p):
        Ap = self.A[p]
        self.cnts[p].fill(0)
        tot = 0
        lam2D = self.lam * self.lam * self.D
        for si, s in enumerate(self.subs):
            v = Ap[:, s] @ self.pows
            self.vals[p, si] = v
            c = np.bincount(v, minlength=self.D)
            self.cnts[p, si] = c
            tot += int(np.sum(c * c) - lam2D)
        self.E[p] = tot

    def run(self, budget_s):
        t0 = time.time()
        R, M, n_fixed, d, n_free = self.R, self.M, self.n_fixed, self.d, self.n_free
        rep_all = np.arange(R, dtype=np.int32)
        p_col_all = rep_all[:, None]
        p_3d = rep_all[:, None, None]
        ar_d = self.ar_d
        A, vals, cnts, E, betas = self.A, self.vals, self.cnts, self.E, self.betas
        rng = self.rng
        steps = 0
        while time.time() - t0 < budget_s and self.best_E > 0:
            for step in range(256):
                c = n_fixed + (step % n_free)
                subs = self.col_subs[c]
                wts = self.col_wts[c]
                s_row = subs[None, :]
                r1 = rng.integers(0, M, size=R, dtype=np.int32)
                v_old = A[rep_all, r1, c]
                a = vals[p_col_all, s_row, r1[:, None]]
                base_a = a - v_old[:, None] * wts[None, :]
                a_all = base_a[:, :, None] + wts[None, :, None] * ar_d[None, None, :]
                c_all = cnts[p_3d, subs[None, :, None], a_all]
                c0 = c_all - (ar_d[None, None, :] == v_old[:, None, None])
                cost = 2 * c0.sum(axis=1)
                cur_cost = cost[rep_all, v_old]
                dE_all = cost - cur_cost[:, None]

                logits = -betas[:, None] * dE_all
                logits -= logits.max(axis=1, keepdims=True)
                probs = np.exp(np.maximum(logits, -50.0))
                cdf = np.cumsum(probs, axis=1)
                cdf /= cdf[:, -1:]
                u = rng.random((R, 1))
                v_new = np.minimum((u > cdf).sum(axis=1), d - 1).astype(np.int32)

                changed = v_new != v_old
                if changed.any():
                    p_acc = rep_all[changed]
                    p2 = p_acc[:, None]
                    r1_acc = r1[changed]
                    vn_acc = v_new[changed]
                    a_acc = a[changed]
                    ap_acc = a_all[p_acc, :, vn_acc]
                    A[p_acc, r1_acc, c] = vn_acc
                    vals[p2, s_row, r1_acc[:, None]] = ap_acc
                    cnts[p2, s_row, a_acc] -= 1
                    cnts[p2, s_row, ap_acc] += 1
                    E[p_acc] += dE_all[p_acc, vn_acc]
                    mn = int(E[p_acc].min())
                    if mn < self.best_E:
                        self.best_E = mn
                        self.best_A = A[int(np.argmin(E))].copy()
                        if mn == 0:
                            break
                if (step + 1) % 32 == 0:
                    off = ((step + 1) // 32) % 2
                    for i in range(off, R - 1, 2):
                        arg = (betas[i] - betas[i + 1]) * (E[i] - E[i + 1])
                        if arg >= 0.0 or rng.random() < np.exp(arg):
                            A[[i, i + 1]] = A[[i + 1, i]]
                            vals[[i, i + 1]] = vals[[i + 1, i]]
                            cnts[[i, i + 1]] = cnts[[i + 1, i]]
                            E[i], E[i + 1] = E[i + 1], E[i]
            steps += 256
        return self.best_A, self.best_E, steps, time.time() - t0


def check_case(n, d, pt_s, lbfgs_s):
    prob = Problem(n, d)
    rng = np.random.default_rng(123)
    pt = IndexDOAPT(prob, rng, n_reps=16)
    init_E = pt.best_E
    W, best_E, steps, dt = pt.run(pt_s)
    # Count singleton row-pair overlaps on cut 0
    S, Sc = prob.cuts[0]
    B = np.zeros((prob.D, prob.D), dtype=np.int32)
    x = W[:, S] @ (d ** np.arange(len(S) - 1, -1, -1))
    y = W[:, Sc] @ (d ** np.arange(len(Sc) - 1, -1, -1))
    B[x, y] = 1
    C = B @ B.T
    np.fill_diagonal(C, 0)
    sing = int(np.sum(C == 1))
    multi = int(np.sum(C >= 2))
    # Build random-phase state on W
    psi0 = np.zeros(prob.shape, dtype=complex)
    psi0[tuple(W.T)] = np.exp(1j * rng.uniform(0, 2 * np.pi, len(W))) / np.sqrt(len(W))
    e0 = prob.cut_errors(psi0)
    print(f"({n},{d}) M={len(W)} init_E={init_E} -> best_E={best_E} in {dt:.2f}s ({steps} steps); "
          f"cut0 sing={sing} multi={multi}; init max_err={e0.max():.4f} A4={2*np.sum(e0**2):.2f}")

    if lbfgs_s > 0:
        N, to_c, to_r, fg, _, _ = _make(prob)
        t0 = time.time()
        st = {"x": to_r(psi0)}
        def cb(xk):
            st["x"] = xk.copy()
            if time.time() - t0 > lbfgs_s:
                raise StopIteration
        try:
            res = minimize(fg, to_r(psi0), jac=True, method="L-BFGS-B", callback=cb,
                           options={"maxiter": 400, "maxcor": 25})
            xf = res.x
        except StopIteration:
            xf = st["x"]
        psi1 = to_c(xf)
        psi1 /= np.linalg.norm(psi1)
        e1 = prob.cut_errors(psi1)
        print(f"   full-space L-BFGS ({time.time()-t0:.2f}s): max_err={e1.max():.6g} A4={2*np.sum(e1**2):.4f}")


if __name__ == "__main__":
    t_all = time.time()
    check_case(4, 4, 0.5, 1.5)
    check_case(6, 4, 1.5, 3.5)
    check_case(8, 4, 3.0, 0.0)
    print(f"Total diag time: {time.time() - t_all:.2f}s")

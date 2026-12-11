"""Population-based global stochastic search for AME(n, d) states.

Two-stage generic (n, d) global-stochastic architecture:
  1. Compact Combinatorial Multi-Island Parallel Tempering + Crossover (Stage 1):
     Searches D x (n-k) orthogonal-array tables (D = d^k, k = n//2) using vectorized multi-island
     parallel tempering (independent temperature ladders to preserve structural diversity across
     equivalence classes) with conflict-targeted Heat-Bath (Gibbs) updates, Hamming-1 prefix-neighbor
     swaps, general swaps, replica exchange, column crossover, and conflict-guided discrete polish on
     the exact k-marginal collision energy E_OA = sum_{|S|=k} sum_x (count_S(x) - 1)^2.
     Exact E_OA = 0 yields an exact AME(n, d) state immediately; otherwise produces a diverse elite
     pool of minimum-defect near-OA supports across independent islands for any d (including d = 6).
  2. Memetic Evolutionary State Population (Stage 2):
     Maintains a diverse population of quantum states seeded from the multi-island near-OA pool
     (with random non-local support phases, plain supports, varied complex/real perturbations) plus
     random states. Evolves the population via:
       - Fast Gershgorin-certified Newton-Schulz batched polar projections (eigh/SVD fallback),
       - Deep split waves: half run batched Product-Space RRR (Reflect-Reflect-Relax with a ladder
         of relaxation rates beta_p to escape non-intersecting fixed-point traps) and half run deep
         cyclic Sinkhorn/polar sweeps (1000+ sweeps for small N*ncut),
       - Single-site local-unitary (LU) Procrustes alignment followed by state crossover
         (spherical blend, LU-aligned Differential Evolution, coordinate/phase crossover),
       - Multi-scale stochastic mutations (2-qudit entangling kicks, amplitude sharpening,
         fresh near-OA immigrants),
       - Basin-diversity selection + L-BFGS refinement on sum_cuts ||D MM^+ - I||_F^2 on both best
         elites and best fresh children + matrix-free LM polish (r1s2).
"""
from __future__ import annotations

import itertools
import os
import sys
import time

import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from strategies.r1s2 import _lm_polish, _make  # noqa: E402
from strategies.r1s3 import Ansatz, _loss_grad, _lsq_polish, _prime_power  # noqa: E402

try:
    from threadpoolctl import threadpool_limits
except ImportError:  # pragma: no cover
    threadpool_limits = None

NAME = "r3s3"
PARENT = "r1s2"
IDEA = ("Two-stage population global search: multi-island vectorized parallel tempering (conflict "
        "Heat-Bath + Hamming-1 prefix swaps + column crossover) on compact D x (n-k) near-OA supports, "
        "followed by memetic evolutionary state population with Gershgorin-certified Newton-Schulz "
        "batched RRR + Sinkhorn waves, LU-aligned crossover/DE, entangling mutations, and L-BFGS+LM.")


# ------------------------------------------------------------------ Stage 1: Multi-Island Discrete OA PT
class _OAParallelTempering:
    """Vectorized multi-island parallel tempering + Heat-Bath + Hamming-1 swaps + column crossover."""

    def __init__(self, problem, rng, n_islands=4, reps_per_island=16):
        self.problem = problem
        self.n, self.d, self.k, self.D = problem.n, problem.d, problem.k, problem.D
        self.n_free = self.n - self.k
        self.n_islands = n_islands
        self.rpi = reps_per_island
        self.R = n_islands * reps_per_island
        self.rng = rng

        all_subs = [s for s in itertools.combinations(range(self.n), self.k) if any(c >= self.k for c in s)]
        self.subs = all_subs
        self.n_sub = len(all_subs)
        self.pows = self.d ** np.arange(self.k - 1, -1, -1, dtype=np.int32)
        self.ar_d = np.arange(self.d, dtype=np.int32)

        self.col_subs = {}
        self.col_wts = {}
        for c in range(self.k, self.n):
            cs, cw = [], []
            for si, s in enumerate(all_subs):
                if c in s:
                    cs.append(si)
                    cw.append(int(self.pows[s.index(c)]))
            self.col_subs[c] = np.array(cs, dtype=np.int32)
            self.col_wts[c] = np.array(cw, dtype=np.int32)

        avg_m = float(np.mean([len(v) for v in self.col_subs.values()])) if self.col_subs else 1.0
        t_min = 0.14
        t_max = max(3.0, 1.15 * avg_m)
        island_betas = 1.0 / np.geomspace(t_min, t_max, self.rpi)
        self.betas = np.tile(island_betas, self.n_islands)

        base = np.array(np.unravel_index(np.arange(self.D, dtype=np.int32), (self.d,) * self.k)).T
        self.A = np.empty((self.R, self.D, self.n), dtype=np.int32)
        self.A[:, :, :self.k] = base[None, :, :]
        bal = np.repeat(np.arange(self.d, dtype=np.int32), self.D // self.d)
        for p in range(self.R):
            for c in range(self.k, self.n):
                self.A[p, :, c] = rng.permutation(bal)

        self.vals = np.empty((self.R, self.n_sub, self.D), dtype=np.int32)
        self.cnts = np.zeros((self.R, self.n_sub, self.D), dtype=np.int32)
        self.E = np.zeros(self.R, dtype=np.int64)
        for p in range(self.R):
            self._recompute_replica(p)

        self.best_E = int(self.E.min())
        self.best_A = self.A[int(np.argmin(self.E))].copy()
        self.island_elites = [{} for _ in range(self.n_islands)]
        self._record_elites()

    def _recompute_replica(self, p):
        Ap = self.A[p]
        self.cnts[p].fill(0)
        tot = 0
        for si, s in enumerate(self.subs):
            v = Ap[:, s] @ self.pows
            self.vals[p, si] = v
            c = np.bincount(v, minlength=self.D)
            self.cnts[p, si] = c
            tot += int(np.sum(c * c) - self.D)
        self.E[p] = tot

    def _eval_array(self, Arr):
        tot = 0
        for s in self.subs:
            v = Arr[:, s] @ self.pows
            c = np.bincount(v, minlength=self.D)
            tot += int(np.sum(c * c) - self.D)
        return tot

    def _record_elites(self, max_per_island=6):
        for isl in range(self.n_islands):
            lo, hi = isl * self.rpi, (isl + 1) * self.rpi
            order = lo + np.argsort(self.E[lo:hi])
            el = self.island_elites[isl]
            for p in order[:3]:
                e = int(self.E[p])
                if e < self.best_E:
                    self.best_E = e
                    self.best_A = self.A[p].copy()
                key = self.A[p, :, self.k:].tobytes()
                if key not in el:
                    if len(el) < max_per_island:
                        el[key] = (e, self.A[p].copy())
                    else:
                        worst_k = max(el, key=lambda kk: el[kk][0])
                        if e < el[worst_k][0]:
                            del el[worst_k]
                            el[key] = (e, self.A[p].copy())

    def _pick_rows(self, conflict_prob=0.65):
        R, D = self.R, self.D
        rng = self.rng
        # Skip expensive full-table conflict scan when energy is still high (nearly all rows collide)
        if self.best_E > 2 * D or rng.random() >= conflict_prob:
            return rng.integers(0, D, size=R, dtype=np.int32)
        p_idx = np.arange(R, dtype=np.int32)[:, None, None]
        s_idx = np.arange(self.n_sub, dtype=np.int32)[None, :, None]
        row_bad = (self.cnts[p_idx, s_idx, self.vals] > 1).any(axis=1)
        scores = row_bad * rng.random((R, D))
        r = np.argmax(scores, axis=1).astype(np.int32)
        has_bad = row_bad.any(axis=1)
        if not has_bad.all():
            r[~has_bad] = rng.integers(0, D, size=int((~has_bad).sum()), dtype=np.int32)
        return r

    def step_batch(self, n_steps=320):
        R, D, k, d, n_free = self.R, self.D, self.k, self.d, self.n_free
        if n_free == 0 or self.n_sub == 0:
            return
        rep_all = np.arange(R, dtype=np.int32)
        p_col_all = rep_all[:, None]
        p_3d = rep_all[:, None, None]
        ar_d = self.ar_d
        A, vals, cnts, E, betas = self.A, self.vals, self.cnts, self.E, self.betas
        rng = self.rng

        for step in range(n_steps):
            c = k + (step % n_free)
            subs = self.col_subs[c]
            wts = self.col_wts[c]
            s_row = subs[None, :]
            mode = (step // n_free) % 3

            if mode == 0:
                r1 = self._pick_rows(conflict_prob=0.70)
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
                    if E[p_acc].min() <= self.best_E:
                        self._record_elites()
                        if self.best_E == 0:
                            return
            else:
                r1 = self._pick_rows(conflict_prob=0.65)
                if mode == 1:
                    j = int(rng.integers(k))
                    stride = int(self.pows[j])
                    dj = (r1 // stride) % d
                    dj_new = (dj + rng.integers(1, d, size=R, dtype=np.int32)) % d
                    r2 = r1 + (dj_new - dj) * stride
                else:
                    r2 = rng.integers(0, D - 1, size=R, dtype=np.int32)
                    r2 = r2 + (r2 >= r1)

                v1 = A[rep_all, r1, c]
                v2 = A[rep_all, r2, c]
                delta = v2 - v1
                active = delta != 0
                if active.any():
                    pa = rep_all[active]
                    r1a, r2a, da = r1[active], r2[active], delta[active]
                    p_col = pa[:, None]
                    a = vals[p_col, s_row, r1a[:, None]]
                    b = vals[p_col, s_row, r2a[:, None]]
                    dw = da[:, None] * wts[None, :]
                    ap = a + dw
                    bp = b - dw

                    ca = cnts[p_col, s_row, a]
                    cb = cnts[p_col, s_row, b]
                    cap = cnts[p_col, s_row, ap]
                    cbp = cnts[p_col, s_row, bp]
                    dE = (2 * (cap + cbp - ca - cb) + 4
                          + 2 * (a == b) + 2 * (ap == bp)
                          - 2 * (a == bp) - 2 * (b == ap)).sum(axis=1)

                    u = rng.random(len(pa))
                    acc_mask = (dE <= 0) | (u < np.exp(-np.minimum(dE * betas[pa], 50.0)))
                    if acc_mask.any():
                        p_acc = pa[acc_mask]
                        p2 = p_acc[:, None]
                        r1_acc, r2_acc = r1a[acc_mask], r2a[acc_mask]
                        a_acc, b_acc = a[acc_mask], b[acc_mask]
                        ap_acc, bp_acc = ap[acc_mask], bp[acc_mask]

                        A[p_acc, r1_acc, c] = v2[active][acc_mask]
                        A[p_acc, r2_acc, c] = v1[active][acc_mask]
                        vals[p2, s_row, r1_acc[:, None]] = ap_acc
                        vals[p2, s_row, r2_acc[:, None]] = bp_acc
                        cnts[p2, s_row, a_acc] -= 1
                        cnts[p2, s_row, b_acc] -= 1
                        cnts[p2, s_row, ap_acc] += 1
                        cnts[p2, s_row, bp_acc] += 1
                        E[p_acc] += dE[acc_mask]
                        if E[p_acc].min() <= self.best_E:
                            self._record_elites()
                            if self.best_E == 0:
                                return

            # Within-island replica exchange every 16 steps (keeps islands independent!)
            if (step + 1) % 16 == 0:
                offset = ((step + 1) // 16) % 2
                for isl in range(self.n_islands):
                    lo = isl * self.rpi
                    for j_i in range(offset, self.rpi - 1, 2):
                        i = lo + j_i
                        arg = (betas[i] - betas[i + 1]) * (E[i] - E[i + 1])
                        if arg >= 0.0 or rng.random() < np.exp(arg):
                            A[[i, i + 1]] = A[[i + 1, i]]
                            vals[[i, i + 1]] = vals[[i + 1, i]]
                            cnts[[i, i + 1]] = cnts[[i + 1, i]]
                            E[i], E[i + 1] = E[i + 1], E[i]

            # Within-island column crossover every 80 steps
            if n_free >= 2 and (step + 1) % 80 == 0:
                for isl in range(self.n_islands):
                    lo, hi = isl * self.rpi, (isl + 1) * self.rpi
                    order = lo + np.argsort(E[lo:hi])
                    p1 = int(order[0])
                    p2_idx = int(order[int(rng.integers(1, max(2, self.rpi // 3)))])
                    child = A[p1].copy()
                    mask = rng.random(n_free) < 0.5
                    if not mask.any():
                        mask[int(rng.integers(n_free))] = True
                    if mask.all():
                        mask[int(rng.integers(n_free))] = False
                    for j, use2 in enumerate(mask):
                        if use2:
                            child[:, k + j] = A[p2_idx, :, k + j]
                    ec = self._eval_array(child)
                    target = int(order[-1])
                    if ec < E[target]:
                        A[target] = child
                        self._recompute_replica(target)
                        self._record_elites()
                        if self.best_E == 0:
                            return

    def greedy_polish(self, p, max_passes=3):
        d, k, n = self.d, self.k, self.n
        for _ in range(max_passes):
            if self.E[p] == 0:
                break
            improved = False
            bad_rows = set()
            for si in range(self.n_sub):
                v = self.vals[p, si]
                bad = np.flatnonzero(self.cnts[p, si, v] > 1)
                for r in bad:
                    bad_rows.add(int(r))
            if not bad_rows:
                break
            for r in list(bad_rows):
                for c in range(k, n):
                    subs = self.col_subs[c]
                    wts = self.col_wts[c]
                    old_v = int(self.A[p, r, c])
                    a = self.vals[p, subs, r]
                    ca = self.cnts[p, subs, a]
                    best_dE, best_v = 0, old_v
                    for nv in range(d):
                        if nv == old_v:
                            continue
                        ap = a + (nv - old_v) * wts
                        cap = self.cnts[p, subs, ap]
                        dE = int((2 * (cap - ca) + 2).sum())
                        if dE < best_dE:
                            best_dE, best_v = dE, nv
                    if best_dE < 0:
                        ap = a + (best_v - old_v) * wts
                        self.A[p, r, c] = best_v
                        self.vals[p, subs, r] = ap
                        self.cnts[p, subs, a] -= 1
                        self.cnts[p, subs, ap] += 1
                        self.E[p] += best_dE
                        improved = True
            if not improved:
                break
        self._record_elites()

    def collect_diverse_elites(self):
        """Interleave top elites from every island so all equivalence classes are represented."""
        per_isl = [sorted(el.values(), key=lambda x: x[0]) for el in self.island_elites]
        out = []
        max_len = max((len(x) for x in per_isl), default=0)
        for rank in range(max_len):
            for lst in per_isl:
                if rank < len(lst):
                    out.append(lst[rank])
        # Sort primarily to put absolute best first, while keeping diverse island leaders near the top
        out.sort(key=lambda x: x[0])
        return [arr for _, arr in out]

    def run(self, t_lim, log, restart):
        tlog = time.time()
        sweeps = 0
        no_imp = 0
        prev_best = self.best_E
        batch = 320 if self.D <= 64 else 80
        while time.time() < t_lim and self.best_E > 0:
            self.step_batch(batch)
            sweeps += batch
            if sweeps % (batch * 2) == 0:
                for isl in range(self.n_islands):
                    lo, hi = isl * self.rpi, (isl + 1) * self.rpi
                    p_best = lo + int(np.argmin(self.E[lo:hi]))
                    self.greedy_polish(p_best, max_passes=2)
                if self.best_E == 0:
                    break
            if self.best_E < prev_best:
                prev_best = self.best_E
                no_imp = 0
            else:
                no_imp += batch
            now = time.time()
            if now - tlog > 2.5:
                tlog = now
                psi = self.array_to_state(self.best_A)
                e_cuts = self.problem.cut_errors(psi)
                log({"max_err": float(e_cuts.max()), "mean_err": float(e_cuts.mean()),
                     "A4_proxy": float(2.0 * np.sum(e_cuts ** 2)), "oa_E": int(self.best_E),
                     "oa_sweeps": sweeps, "grad_norm": 0.0, "restart": restart, "phase": "oa_pt"})
            if self.D <= 16 and no_imp >= 1280:
                break
            if self.D <= 36 and self.best_E <= 4 and no_imp >= 1280:
                break
            if self.D <= 36 and no_imp >= 4000:
                break
            if self.D <= 64 and no_imp >= 8000:
                break
        for isl in range(self.n_islands):
            lo, hi = isl * self.rpi, (isl + 1) * self.rpi
            p_best = lo + int(np.argmin(self.E[lo:hi]))
            self.greedy_polish(p_best, max_passes=3)
        return self.collect_diverse_elites(), self.best_E, sweeps

    def array_to_state(self, Arr, phases=None):
        psi = np.zeros(self.problem.shape, dtype=complex)
        idx = tuple(Arr[:, j] for j in range(self.n))
        vals = np.ones(self.D, dtype=complex) if phases is None else np.exp(1j * phases)
        np.add.at(psi, idx, vals)
        nrm = np.linalg.norm(psi)
        return psi / nrm if nrm > 0 else psi


# ------------------------------------------------------------------ Stage 2: Gershgorin Newton-Schulz Polar, RRR, LU-Crossover
def _fast_polar_batch(M, ns_iters=3):
    """Exact polar factor U V^H for batch M (P, D, C).
    Uses Frobenius-certified Newton-Schulz (3 iters, <1e-5 accuracy) whenever
    ||Gn - I||_F < 0.75 and min_diag(Gn) > 0.30; falls back to exact eigh/SVD otherwise."""
    P, D, _ = M.shape
    G0 = np.matmul(M, M.conj().swapaxes(-1, -2))
    tr = np.maximum(np.real(np.trace(G0, axis1=-2, axis2=-1)) / D, 1e-30)
    Gn = G0 / tr[:, None, None]
    eye = np.eye(D)[None, :, :]
    dev = np.linalg.norm((Gn - eye).reshape(P, -1), axis=1)
    dmin = np.min(np.real(np.diagonal(Gn, axis1=-2, axis2=-1)), axis=-1)
    fast = (dev < 0.75) & (dmin > 0.30)

    eye3 = 3.0 * eye
    if fast.all():
        Y = M / np.sqrt(tr)[:, None, None]
        for it in range(ns_iters):
            G = Gn if it == 0 else np.matmul(Y, Y.conj().swapaxes(-1, -2))
            Y = 0.5 * np.matmul(eye3 - G, Y)
        return Y

    out = np.empty_like(M)
    if fast.any():
        Yf = M[fast] / np.sqrt(tr[fast])[:, None, None]
        Gf = Gn[fast]
        for it in range(ns_iters):
            G = Gf if it == 0 else np.matmul(Yf, Yf.conj().swapaxes(-1, -2))
            Yf = 0.5 * np.matmul(eye3 - G, Yf)
        out[fast] = Yf

    slow = ~fast
    Ms = M[slow]
    Gs = G0[slow]
    w, U = np.linalg.eigh(Gs)
    if float(w.min()) > 1e-12:
        inv_sqrt = 1.0 / np.sqrt(w)
        G_isq = np.matmul(U * inv_sqrt[:, None, :], U.conj().swapaxes(-1, -2))
        out[slow] = np.matmul(G_isq, Ms)
    else:
        Us, _, Vhs = np.linalg.svd(Ms, full_matrices=False)
        out[slow] = np.matmul(Us, Vhs)
    return out


def _lu_align(psi_ref, psi_mov, sweeps=2):
    n = psi_ref.ndim
    d = psi_ref.shape[0]
    cur = psi_mov.copy()
    for _ in range(sweeps):
        for ax in range(n):
            A = np.moveaxis(psi_ref, ax, 0).reshape(d, -1)
            B = np.moveaxis(cur, ax, 0).reshape(d, -1)
            U, _, Vh = np.linalg.svd(A @ B.conj().T)
            W = U @ Vh
            cur = np.moveaxis(np.tensordot(W, cur, axes=([1], [ax])), 0, ax)
    ov = np.vdot(cur, psi_ref)
    if abs(ov) > 1e-14:
        cur = cur * (ov / abs(ov))
    return cur


def _apply_two_site_kick(psi, rng, sigma):
    n, d = psi.ndim, psi.shape[0]
    i, j = rng.choice(n, size=2, replace=False)
    i, j = int(i), int(j)
    A = rng.normal(size=(d * d, d * d)) + 1j * rng.normal(size=(d * d, d * d))
    H = (A + A.conj().T) / (2.0 * np.sqrt(d * d))
    U = expm(1j * sigma * H)
    rest = [ax for ax in range(n) if ax not in (i, j)]
    perm = [i, j] + rest
    inv = np.argsort(perm)
    T = psi.transpose(perm).reshape(d * d, -1)
    out = (U @ T).reshape(psi.shape).transpose(inv)
    return out / np.linalg.norm(out)


def _crossover(states, ia, ib, ic, rng):
    pa = states[ia]
    pb = _lu_align(pa, states[ib], sweeps=2)
    op = int(rng.integers(3))
    if op == 0:
        alpha = float(rng.uniform(0.15, 0.85))
        child = (1.0 - alpha) * pa + alpha * pb
    elif op == 1:
        pc = _lu_align(pa, states[ic], sweeps=1)
        F = float(rng.uniform(0.3, 0.85))
        child = pa + F * (pb - pc)
    else:
        if rng.random() < 0.5:
            mask = rng.random(pa.shape) < float(rng.uniform(0.25, 0.75))
            child = np.where(mask, pa, pb)
        else:
            child = np.abs(pa) * np.exp(1j * np.angle(pb))
    nrm = np.linalg.norm(child)
    return child / nrm if nrm > 1e-12 else pa.copy()


def _mutate(psi, rng, scale):
    r = rng.random()
    if r < 0.45:
        return _apply_two_site_kick(psi, rng, scale)
    elif r < 0.80:
        noise = rng.normal(size=psi.shape) + 1j * rng.normal(size=psi.shape)
        noise /= np.linalg.norm(noise)
        out = psi + scale * noise
        return out / np.linalg.norm(out)
    else:
        gamma = float(rng.uniform(1.1, 1.5))
        out = (np.abs(psi) ** gamma) * np.exp(1j * np.angle(psi))
        nrm = np.linalg.norm(out)
        if nrm > 1e-12:
            out /= nrm
        noise = rng.normal(size=psi.shape) + 1j * rng.normal(size=psi.shape)
        noise /= np.linalg.norm(noise)
        out = out + (0.2 * scale) * noise
        return out / np.linalg.norm(out)


def _batched_cut_errors(problem, batch_psi):
    P = batch_psi.shape[0]
    D = problem.D
    norms = np.linalg.norm(batch_psi.reshape(P, -1), axis=1)
    X = batch_psi / np.maximum(norms, 1e-30).reshape((P,) + (1,) * problem.n)
    eye = np.eye(D)[None, :, :]
    errs = np.empty((P, len(problem.cuts)), dtype=float)
    for ci, (S, Sc) in enumerate(problem.cuts):
        perm = [0] + [s + 1 for s in S] + [s + 1 for s in Sc]
        M = X.transpose(perm).reshape(P, D, -1)
        A = D * np.matmul(M, M.conj().swapaxes(-1, -2)) - eye
        errs[:, ci] = np.linalg.norm(A.reshape(P, -1), axis=1) / np.sqrt(D)
    return errs


def _batched_polar_wave(problem, batch_psi, n_sweeps, t_lim, log, restart, phase="polar_wave", tol=1e-12):
    P = batch_psi.shape[0]
    D, shape = problem.D, problem.shape
    sD = 1.0 / np.sqrt(D)
    perms = [[0] + [s + 1 for s in S] + [s + 1 for s in Sc] for S, Sc in problem.cuts]
    invs = [list(np.argsort(p)) for p in perms]
    X = batch_psi.copy()
    tlog = time.time()
    best_err = float("inf")
    best_state = X[0].copy()

    check_every = 80 if len(perms) <= 5 else 25
    for sw in range(n_sweeps):
        if time.time() > t_lim:
            break
        for p, ip in zip(perms, invs):
            M = X.transpose(p).reshape(P, D, -1)
            Q = _fast_polar_batch(M, ns_iters=3)
            X = (Q * sD).reshape((P,) + shape).transpose(ip)
        if (sw + 1) % check_every == 0 or sw == n_sweeps - 1:
            errs = _batched_cut_errors(problem, X)
            max_e = errs.max(axis=1)
            bi = int(np.argmin(max_e))
            me = float(max_e[bi])
            if me < best_err:
                best_err = me
                best_state = X[bi].copy()
            now = time.time()
            if me < tol or now - tlog > 2.5:
                tlog = now
                a4 = float(2.0 * np.sum(errs[bi] ** 2))
                log({"max_err": me, "pop_med_err": float(np.median(max_e)),
                     "A4_proxy": a4, "grad_norm": 0.0, "sweep": sw + 1,
                     "restart": restart, "phase": phase})
            if me < tol:
                return X, errs, best_state, best_err, True
            if P > 1 and me < 0.06 and time.time() < t_lim:
                _, _, s_st, s_me, s_hit = _batched_polar_wave(
                    problem, X[bi:bi + 1], 4000, min(t_lim, time.time() + 2.0), log, restart, phase="polar_sprint", tol=tol)
                if s_me < best_err:
                    best_err, best_state = s_me, s_st
                    X[bi] = s_st
                if s_hit:
                    errs = _batched_cut_errors(problem, X)
                    return X, errs, best_state, best_err, True
    errs = _batched_cut_errors(problem, X)
    max_e = errs.max(axis=1)
    bi = int(np.argmin(max_e))
    if float(max_e[bi]) < best_err:
        best_err = float(max_e[bi])
        best_state = X[bi].copy()
    return X, errs, best_state, best_err, False


def _batched_rrr_wave(problem, batch_psi, n_iters, t_lim, log, restart, phase="rrr_wave", tol=1e-12):
    P = batch_psi.shape[0]
    D, n, shape = problem.D, problem.n, problem.shape
    m = len(problem.cuts)
    sD = 1.0 / np.sqrt(D)
    perms = [[0] + [s + 1 for s in S] + [s + 1 for s in Sc] for S, Sc in problem.cuts]
    invs = [list(np.argsort(p)) for p in perms]

    betas = np.linspace(0.35, 0.90, P).reshape((P, 1) + (1,) * n)
    Z = np.repeat(batch_psi[:, None, ...], m, axis=1)
    best_err = float("inf")
    best_state = batch_psi[0].copy()
    best_per_p = np.full(P, float("inf"))
    best_states_p = batch_psi.copy()
    tlog = time.time()
    check_every = 100 if m <= 5 else 25

    for it in range(n_iters):
        if time.time() > t_lim:
            break
        bar = Z.mean(axis=1)
        Y = 2.0 * bar[:, None, ...] - Z
        PB = np.empty_like(Z)
        for ci, (p, ip) in enumerate(zip(perms, invs)):
            M = Y[:, ci].transpose(p).reshape(P, D, -1)
            Q = _fast_polar_batch(M, ns_iters=3)
            PB[:, ci] = (Q * sD).reshape((P,) + shape).transpose(ip)
        Z = Z + betas * (PB - bar[:, None, ...])

        if (it + 1) % check_every == 0 or it == n_iters - 1:
            errs = _batched_cut_errors(problem, bar)
            max_e = errs.max(axis=1)
            better = max_e < best_per_p
            if better.any():
                best_per_p[better] = max_e[better]
                norms = np.linalg.norm(bar[better].reshape(int(better.sum()), -1), axis=1)
                best_states_p[better] = bar[better] / np.maximum(norms, 1e-30).reshape((-1,) + (1,) * n)
            bi = int(np.argmin(max_e))
            me = float(max_e[bi])
            if me < best_err:
                best_err = me
                best_state = bar[bi] / max(float(np.linalg.norm(bar[bi])), 1e-30)
            now = time.time()
            if me < tol or now - tlog > 2.5:
                tlog = now
                a4 = float(2.0 * np.sum(errs[bi] ** 2))
                log({"max_err": me, "pop_med_err": float(np.median(max_e)),
                     "A4_proxy": a4, "grad_norm": 0.0, "it": it + 1,
                     "restart": restart, "phase": phase})
            if me < tol:
                return best_states_p, errs, best_state, best_err, True
            if me < 0.05 and time.time() < t_lim:
                cand = bar[bi:bi + 1] / max(float(np.linalg.norm(bar[bi])), 1e-30)
                _, _, s_st, s_me, s_hit = _batched_polar_wave(
                    problem, cand, 3000, min(t_lim, time.time() + 2.0), log, restart, phase="rrr_to_polar", tol=tol)
                if s_me < best_err:
                    best_err, best_state = s_me, s_st
                    best_states_p[bi] = s_st
                    best_per_p[bi] = s_me
                if s_hit:
                    errs = _batched_cut_errors(problem, best_states_p)
                    return best_states_p, errs, best_state, best_err, True

    errs = _batched_cut_errors(problem, best_states_p)
    return best_states_p, errs, best_state, best_err, False


def _lbfgs_refine(problem, fg, to_c, to_r, psi, maxiter, t_lim, log=None, restart=0):
    x0 = to_r(psi / np.linalg.norm(psi))
    st = {"it": 0, "g": np.zeros_like(x0), "f": float("inf"), "x": x0, "hist": [],
          "why": "maxiter", "tlog": time.time()}

    def wrapped_fg(x):
        f, g = fg(x)
        st["f"] = float(f)
        st["g"] = g
        return f, g

    def cb(xk):
        st["it"] += 1
        st["x"] = xk.copy()
        st["hist"].append(st["f"])
        now = time.time()
        gn = float(np.linalg.norm(st["g"]))
        if log is not None and now - st["tlog"] > 2.5:
            st["tlog"] = now
            p_cur = to_c(xk)
            e = problem.cut_errors(p_cur)
            log({"max_err": float(e.max()), "mean_err": float(e.mean()),
                 "A4_proxy": float(2.0 * np.sum(e ** 2)), "loss": st["f"],
                 "grad_norm": gn, "restart": restart, "phase": "lbfgs", "it": st["it"]})
        if st["f"] < 1e-24 * problem.D:
            st["why"] = "hit"
            raise StopIteration
        if now > t_lim:
            st["why"] = "time_limit"
            raise StopIteration
        if gn < 1e-7 * max(1.0, st["f"]):
            st["why"] = "grad_tol"
            raise StopIteration
        if len(st["hist"]) > 50 and st["hist"][-50] - st["hist"][-1] < 1e-6 * max(st["hist"][-1], 1e-12):
            st["why"] = "stalled"
            raise StopIteration

    try:
        res = minimize(wrapped_fg, x0, jac=True, method="L-BFGS-B", callback=cb,
                       options={"maxiter": maxiter, "maxcor": 25, "ftol": 0.0, "gtol": 0.0, "maxfun": 4 * maxiter})
        x = res.x
        if st["why"] == "maxiter" and res.status == 0:
            st["why"] = "grad_tol"
    except StopIteration:
        x = st["x"]

    f_un, g_un = fg(x)
    gn_true = float(np.linalg.norm(g_un))
    psi_out = to_c(x)
    nrm = np.linalg.norm(psi_out)
    if nrm > 0:
        psi_out = psi_out / nrm
    e = problem.cut_errors(psi_out)
    me = float(e.max())
    a4 = float(2.0 * np.sum(e ** 2))
    conv = st["why"] in ("hit", "grad_tol", "stalled")
    return psi_out, me, a4, float(f_un), gn_true, conv, st["why"]


# ------------------------------------------------------------------ Compact Orbit-Basis Differential Evolution
def _orbit_de_cycle(problem, rng, kind, t_lim, log, restart):
    """Differential Evolution (DE/current-to-best/1/bin) + memetic L-BFGS/LM in compact orbit basis."""
    ans = Ansatz(problem, kind, rng, "I")
    if not ans.orbits or ans.dim < 2 or ans.dim > 2000:
        return None, float("inf")
    m = ans.dim
    dim_r = 2 * m

    def f_only(x):
        psi = ans.embed(x[:m] + 1j * x[m:])
        f, _ = _loss_grad(problem, ans, psi)
        return float(f)

    def fg_orb(x):
        psi = ans.embed(x[:m] + 1j * x[m:])
        f, G = _loss_grad(problem, ans, psi)
        Gp = ans.pullback(G)
        return float(f), np.concatenate([2.0 * Gp.real, 2.0 * Gp.imag])

    # Initialize DE population on unit sphere in compact orbit space
    P_de = 12 if dim_r <= 400 else 8
    pop = rng.normal(size=(P_de, dim_r))
    pop /= np.linalg.norm(pop, axis=1, keepdims=True)
    fits = np.array([f_only(pop[i]) for i in range(P_de)], dtype=float)

    # Short DE generations to globally mix orbit parameters before memetic L-BFGS
    de_end = min(t_lim, time.time() + min(1.5, max(0.3, 0.3 * (t_lim - time.time()))))
    gen = 0
    while time.time() < de_end and gen < 25:
        gen += 1
        bi = int(np.argmin(fits))
        x_best = pop[bi]
        for i in range(P_de):
            if time.time() >= de_end:
                break
            idxs = [j for j in range(P_de) if j != i]
            r1, r2 = rng.choice(idxs, size=2, replace=False)
            F = float(rng.uniform(0.4, 0.9))
            mut = pop[i] + F * (x_best - pop[i]) + F * (pop[r1] - pop[r2])
            mask = rng.random(dim_r) < 0.7
            mask[int(rng.integers(dim_r))] = True
            trial = np.where(mask, mut, pop[i])
            ft = f_only(trial)
            if ft < fits[i]:
                pop[i], fits[i] = trial, ft

    # Memetic L-BFGS + LM polish on top-2 DE elites
    best_psi, best_err = None, float("inf")
    order = np.argsort(fits)
    for k_i in range(min(2, P_de)):
        if time.time() >= t_lim:
            break
        x0 = pop[int(order[k_i])]
        st = {"it": 0, "g": np.zeros(dim_r), "f": float("inf"), "x": x0, "hist": [], "why": "maxiter", "tlog": time.time()}

        def w_fg(x):
            f, g = fg_orb(x)
            st["f"], st["g"] = f, g
            return f, g

        def cb(xk):
            st["it"] += 1
            st["x"] = xk.copy()
            st["hist"].append(st["f"])
            now = time.time()
            gn = float(np.linalg.norm(st["g"]))
            if now - st["tlog"] > 2.5:
                st["tlog"] = now
                p_c = ans.embed(xk[:m] + 1j * xk[m:])
                e = problem.cut_errors(p_c)
                log({"max_err": float(e.max()), "A4_proxy": float(2.0 * np.sum(e ** 2)),
                     "loss": st["f"], "grad_norm": gn, "restart": restart, "phase": "orbit_de_lbfgs",
                     "ansatz": ans.label, "it": st["it"]})
            if st["f"] < 1e-24 * problem.D:
                st["why"] = "hit"
                raise StopIteration
            if now > t_lim:
                st["why"] = "time_limit"
                raise StopIteration
            if gn < 1e-8 * max(1.0, st["f"]):
                st["why"] = "grad_tol"
                raise StopIteration
            if len(st["hist"]) > 80 and st["hist"][-80] - st["hist"][-1] < 1e-6 * max(st["hist"][-1], 1e-12):
                st["why"] = "stalled"
                raise StopIteration

        try:
            res = minimize(w_fg, x0, jac=True, method="L-BFGS-B", callback=cb,
                           options={"maxiter": 600, "maxcor": 30, "ftol": 0.0, "gtol": 0.0, "maxfun": 2500})
            xf = res.x
            if st["why"] == "maxiter" and res.status == 0:
                st["why"] = "grad_tol"
        except StopIteration:
            xf = st["x"]

        f_end, g_end = fg_orb(xf)
        psi = ans.embed(xf[:m] + 1j * xf[m:])
        psi /= np.linalg.norm(psi)
        e = problem.cut_errors(psi)
        me = float(e.max())
        if 1e-12 < me < 1e-2 and time.time() < t_lim:
            xf2 = _lsq_polish(problem, ans, xf, t_lim)
            psi2 = ans.embed(xf2[:m] + 1j * xf2[m:])
            psi2 /= np.linalg.norm(psi2)
            e2 = problem.cut_errors(psi2)
            if float(e2.max()) < me:
                psi, e, me = psi2, e2, float(e2.max())
        log({"max_err": me, "A4_proxy": float(2.0 * np.sum(e ** 2)), "loss": f_end,
             "grad_norm": float(np.linalg.norm(g_end)), "converged": st["why"] != "time_limit",
             "why": st["why"], "restart": restart, "phase": "orbit_de_end", "ansatz": ans.label})
        if me < best_err:
            best_psi, best_err = psi, me
        if best_err < 1e-12:
            break
    return best_psi, best_err


# ------------------------------------------------------------------ Main entry point
def search(problem, rng, budget_s, log):
    if threadpool_limits is not None:
        with threadpool_limits(1):
            return _search(problem, rng, budget_s, log)
    return _search(problem, rng, budget_s, log)


def _search(problem, rng, budget_s, log):
    t0 = time.time()
    t_end = t0 + budget_s
    N, to_c, to_r, fg, _, _ = _make(problem)
    D, n, d = problem.D, problem.n, problem.d
    ncut = len(problem.cuts)

    best_psi, best_err = None, float("inf")
    restart = 0
    last_log = [0.0]

    def emit(m, force=False):
        now = time.time()
        if force or now - last_log[0] >= 0.4:
            last_log[0] = now
            log(m)

    def update_best(psi, err):
        nonlocal best_psi, best_err
        if err < best_err:
            best_psi = psi / np.linalg.norm(psi)
            best_err = err
            return True
        return False

    def polish_if_close(psi, err):
        if 1e-12 < err < 0.06 and time.time() < t_end - 0.1:
            if N * ncut <= 12000:
                _, _, p2, e2, _ = _batched_polar_wave(
                    problem, psi[None, ...], 3000, min(t_end, time.time() + 2.5), log, restart, phase="polar_polish")
                if e2 < err:
                    psi, err = p2, e2
            if 1e-12 < err < 0.05 and time.time() < t_end - 0.1:
                p3 = _lm_polish(problem, psi / np.linalg.norm(psi), min(t_end, time.time() + 3.0), log, iters=30)
                p3 = p3 / np.linalg.norm(p3)
                e3 = float(problem.cut_errors(p3).max())
                if e3 < err:
                    psi, err = p3, e3
        return psi, err

    # Use batched RRR + Sinkhorn waves when N*ncut is small/moderate (incl. (4,6));
    # use direct L-BFGS memetic evolution on larger N*ncut (e.g. (6,4), (8,4)).
    use_batched_proj = (N * ncut <= 12000)
    pop_size = 16 if (use_batched_proj and N <= 2000) else (4 if N <= 8192 else 3)
    orbit_kinds = []
    if _prime_power(n - 1):
        orbit_kinds.append("psl")
    if _prime_power(n):
        orbit_kinds.append("agl")
    orb_idx = 0

    while time.time() < t_end - 0.15:
        restart += 1
        rem = t_end - time.time()

        # Periodically run compact orbit-basis Differential Evolution + memetic L-BFGS/LM
        if orbit_kinds and restart % 2 == 0 and rem > 1.0:
            kind = orbit_kinds[orb_idx % len(orbit_kinds)]
            orb_idx += 1
            t_orb = min(t_end, time.time() + min(rem * 0.45, 6.0 if N <= 8192 else 25.0))
            p_orb, e_orb = _orbit_de_cycle(problem, rng, kind, t_orb, emit, restart)
            if p_orb is not None:
                p_orb, e_orb = polish_if_close(p_orb, e_orb)
                update_best(p_orb, e_orb)
                if best_err < 1e-12:
                    return best_psi
            continue

        # ---- Stage 1: Compact Combinatorial PT on D x (n-k) near-OA supports ----
        elites = []
        pt = None
        if 4 <= D <= 512 and (n - problem.k) >= 1 and rem > 0.5:
            n_isl, rpi = (1, 64) if D <= 64 else (1, 32)
            pt = _OAParallelTempering(problem, rng, n_islands=n_isl, reps_per_island=rpi)
            pt_budget = min(rem * 0.25, 3.5 if D <= 36 else (2.5 if D <= 64 else 8.0))
            elites, best_oa_E, oa_sweeps = pt.run(time.time() + pt_budget, log, restart)
            if elites:
                psi_oa = pt.array_to_state(elites[0])
                e_oa = problem.cut_errors(psi_oa)
                me_oa = float(e_oa.max())
                a4_oa = float(2.0 * np.sum(e_oa ** 2))
                update_best(psi_oa, me_oa)
                emit({"max_err": me_oa, "mean_err": float(e_oa.mean()), "A4_proxy": a4_oa,
                      "oa_E": int(best_oa_E), "oa_elites": len(elites), "oa_sweeps": oa_sweeps,
                      "grad_norm": 0.0, "restart": restart, "phase": "oa_pt_end"}, force=True)
                if best_err < 1e-12:
                    return best_psi

        # ---- Stage 2: Build diverse initial continuous population ----
        init_states = []
        eps_grid = ([0.005, 0.015, 0.04, 0.08, 0.15, 0.25, 0.40, 0.60]
                    if use_batched_proj else [0.005, 0.02, 0.06, 0.15])
        for idx in range(pop_size):
            if elites and (idx < max(2, int(0.8 * pop_size)) or not use_batched_proj):
                arr = elites[idx % len(elites)]
                use_ph = (idx % 4 == 3) if use_batched_proj else (idx == pop_size - 1 and pop_size >= 4)
                phases = rng.uniform(0, 2 * np.pi, D) if use_ph else None
                base_psi = pt.array_to_state(arr, phases=phases)
                eps = eps_grid[idx % len(eps_grid)]
                noise = problem.random_state(rng)
                if use_batched_proj and idx % 5 == 2:
                    noise = noise.real.astype(complex)
                    noise /= np.linalg.norm(noise)
                cand = base_psi + eps * noise
                cand /= np.linalg.norm(cand)
            else:
                cand = problem.random_state(rng)
            init_states.append(cand)
        pop_arr = np.stack(init_states, axis=0)

        # ---- Stage 2a: Deep Batched Split RRR + Sinkhorn Wave (or initial L-BFGS for larger N) ----
        cycle_frac = 0.72 if use_batched_proj else (0.35 if N <= 8192 else 0.48)
        cycle_end = min(t_end, time.time() + max(rem * cycle_frac, 4.0))
        if use_batched_proj and time.time() < cycle_end - 0.15:
            half = pop_size // 2
            pol_sw = 1200 if N * ncut <= 6000 else 200
            rrr_it = 1200 if N * ncut <= 6000 else 200
            t_pol = min(cycle_end, time.time() + (4.5 if N * ncut <= 6000 else 2.0))
            p_arr, p_errs, b_p, me_p, _ = _batched_polar_wave(
                problem, pop_arr[:half], pol_sw, t_pol, log, restart, phase="polar_init")
            b_p, me_p = polish_if_close(b_p, me_p)
            update_best(b_p, me_p)
            if best_err < 1e-12:
                return best_psi

            t_rrr = min(cycle_end, time.time() + (4.0 if N * ncut <= 6000 else 2.0))
            r_arr, r_errs, b_r, me_r, _ = _batched_rrr_wave(
                problem, pop_arr[half:], rrr_it, t_rrr, log, restart, phase="rrr_init")
            b_r, me_r = polish_if_close(b_r, me_r)
            update_best(b_r, me_r)
            if best_err < 1e-12:
                return best_psi

            pop_arr = np.concatenate([p_arr, r_arr], axis=0)
            pop_errs = np.concatenate([p_errs.max(axis=1), r_errs.max(axis=1)], axis=0)
            # Refine both best polar and best RRR with L-BFGS right away
            for cand_st in (b_p, b_r):
                if time.time() >= cycle_end - 0.1:
                    break
                p_ref, me, a4, f_val, gn, conv, why = _lbfgs_refine(
                    problem, fg, to_c, to_r, cand_st, 220, min(cycle_end, time.time() + 1.2), log=log, restart=restart)
                p_ref, me = polish_if_close(p_ref, me)
                imp = update_best(p_ref, me)
                emit({"max_err": me, "best_err": best_err, "A4_proxy": a4, "loss": f_val,
                      "grad_norm": gn, "converged": conv, "why": why,
                      "restart": restart, "gen": 0, "phase": "init_lbfgs"}, force=imp or True)
                if best_err < 1e-12:
                    return best_psi
                worst_i = int(np.argmax(pop_errs))
                if me < pop_errs[worst_i]:
                    pop_arr[worst_i], pop_errs[worst_i] = p_ref, me
        else:
            pop_errs = np.empty(pop_size, dtype=float)
            per_s = 2.4 if N <= 8192 else 24.0
            maxit = 450 if N <= 8192 else 250
            for ci in range(pop_size):
                if time.time() >= cycle_end - 0.1:
                    pop_errs[ci] = float(problem.cut_errors(pop_arr[ci]).max())
                    continue
                p_ref, me, a4, f_val, gn, conv, why = _lbfgs_refine(
                    problem, fg, to_c, to_r, pop_arr[ci], maxit, min(cycle_end, time.time() + per_s), log=log, restart=restart)
                p_ref, me = polish_if_close(p_ref, me)
                pop_arr[ci], pop_errs[ci] = p_ref, me
                imp = update_best(p_ref, me)
                emit({"max_err": me, "best_err": best_err, "A4_proxy": a4, "loss": f_val,
                      "grad_norm": gn, "converged": conv, "why": why,
                      "restart": restart, "gen": 0, "idx": ci, "phase": "init_lbfgs"}, force=imp or ci == pop_size - 1)
                if best_err < 1e-12:
                    return best_psi

        # ---- Stage 2b: Memetic Evolutionary Generations ----
        gen = 0
        stagnant = 0
        cycle_best = float(pop_errs.min())
        mut_scales = np.geomspace(0.05, 0.85, max(pop_size, 2))

        while time.time() < cycle_end - 0.15 and time.time() < t_end - 0.15:
            gen += 1
            order = np.argsort(pop_errs)
            pop_arr = pop_arr[order]
            pop_errs = pop_errs[order]

            n_elite = max(1, pop_size // 4) if pop_size <= 4 else max(2, pop_size // 4)
            n_imm = max(1, pop_size // 5) if pop_size > 4 else (1 if gen % 2 == 0 else 0)
            new_children = []
            states_list = [pop_arr[i] for i in range(pop_size)]
            for idx in range(n_elite, pop_size):
                if elites and n_imm > 0 and idx >= pop_size - n_imm:
                    arr = elites[int(rng.integers(len(elites)))]
                    phases = rng.uniform(0, 2 * np.pi, D) if (use_batched_proj and rng.random() < 0.4) else None
                    base = pt.array_to_state(arr, phases=phases)
                    eps = float(10 ** rng.uniform(-2.3, -0.3 if use_batched_proj else -1.0))
                    noise = problem.random_state(rng)
                    if use_batched_proj and rng.random() < 0.25:
                        noise = noise.real.astype(complex)
                        noise /= np.linalg.norm(noise)
                    child = base + eps * noise
                    child /= np.linalg.norm(child)
                else:
                    def pick():
                        i1, i2 = int(rng.integers(pop_size)), int(rng.integers(pop_size))
                        return i1 if pop_errs[i1] <= pop_errs[i2] else i2

                    ia = pick()
                    ib = pick()
                    if ib == ia and pop_size > 1:
                        ib = (ia + int(rng.integers(1, pop_size))) % pop_size
                    ic = int(rng.integers(pop_size))
                    if pop_size >= 2 and rng.random() < 0.65:
                        child = _crossover(states_list, ia, ib, ic, rng)
                    else:
                        child = states_list[ia].copy()
                    if rng.random() < 0.90:
                        sc = float(mut_scales[int(rng.integers(len(mut_scales)))])
                        child = _mutate(child, rng, sc)
                new_children.append(child)

            children_arr = np.stack(new_children, axis=0)
            if use_batched_proj:
                if gen % 2 == 1:
                    pol_sw = 2000 if N * ncut <= 6000 else 200
                    t_w = min(cycle_end, time.time() + (3.5 if N * ncut <= 6000 else 2.0))
                    children_arr, c_errs_mat, b_st, b_me, _ = _batched_polar_wave(
                        problem, children_arr, pol_sw, t_w, log, restart, phase="polar_gen")
                else:
                    rrr_it = 2000 if N * ncut <= 6000 else 200
                    t_w = min(cycle_end, time.time() + (3.5 if N * ncut <= 6000 else 2.0))
                    children_arr, c_errs_mat, b_st, b_me, _ = _batched_rrr_wave(
                        problem, children_arr, rrr_it, t_w, log, restart, phase="rrr_gen")
                b_st, b_me = polish_if_close(b_st, b_me)
                update_best(b_st, b_me)
                if best_err < 1e-12:
                    return best_psi
                c_errs = c_errs_mat.max(axis=1)
                # Always L-BFGS refine the best fresh child (avoids re-polishing an already-converged elite)
                best_ci = int(np.argmin(c_errs))
                if time.time() < cycle_end - 0.1:
                    p_ref, me, a4, f_val, gn, conv, why = _lbfgs_refine(
                        problem, fg, to_c, to_r, children_arr[best_ci], 200,
                        min(cycle_end, time.time() + 1.0), log=log, restart=restart)
                    p_ref, me = polish_if_close(p_ref, me)
                    imp = update_best(p_ref, me)
                    if me < c_errs[best_ci]:
                        children_arr[best_ci], c_errs[best_ci] = p_ref, me
                    emit({"max_err": me, "best_err": best_err, "A4_proxy": a4, "loss": f_val,
                          "grad_norm": gn, "converged": conv, "why": why,
                          "restart": restart, "gen": gen, "phase": "memetic_lbfgs"}, force=imp or True)
                    if best_err < 1e-12:
                        return best_psi
            else:
                c_errs = np.empty(len(new_children), dtype=float)
                per_s = 2.4 if N <= 8192 else 24.0
                maxit = 450 if N <= 8192 else 250
                for ci in range(len(new_children)):
                    if time.time() >= cycle_end - 0.1:
                        c_errs[ci] = float(problem.cut_errors(children_arr[ci]).max())
                        continue
                    p_ref, me, a4, f_val, gn, conv, why = _lbfgs_refine(
                        problem, fg, to_c, to_r, children_arr[ci], maxit,
                        min(cycle_end, time.time() + per_s), log=log, restart=restart)
                    p_ref, me = polish_if_close(p_ref, me)
                    children_arr[ci], c_errs[ci] = p_ref, me
                    imp = update_best(p_ref, me)
                    emit({"max_err": me, "best_err": best_err, "A4_proxy": a4, "loss": f_val,
                          "grad_norm": gn, "converged": conv, "why": why,
                          "restart": restart, "gen": gen, "phase": "memetic_child"}, force=imp or ci == len(new_children) - 1)
                    if best_err < 1e-12:
                        return best_psi

            # Basin-diversity selection: at most 2 individuals per 1e-3 error band
            combined_arr = np.concatenate([pop_arr[:n_elite], children_arr], axis=0)
            combined_errs = np.concatenate([pop_errs[:n_elite], c_errs], axis=0)
            c_ord = np.argsort(combined_errs)
            selected = []
            for idx_c in c_ord:
                if len(selected) >= pop_size - 2:
                    break
                er_c = float(combined_errs[idx_c])
                near_cnt = sum(1 for s in selected if abs(er_c - float(combined_errs[s])) < 1e-3)
                if near_cnt < 2:
                    selected.append(int(idx_c))
            unselected = [int(i) for i in c_ord if int(i) not in selected]
            while len(selected) < pop_size and unselected:
                if len(selected) >= pop_size - 2:
                    selected.append(unselected.pop(int(rng.integers(len(unselected)))))
                else:
                    selected.append(unselected.pop(0))

            pop_arr = combined_arr[selected]
            pop_errs = combined_errs[selected]

            new_best = float(pop_errs.min())
            if new_best < cycle_best - 1e-4:
                cycle_best = new_best
                stagnant = 0
            else:
                stagnant += 1
            if stagnant >= 3:
                break

    emit({"phase": "done", "max_err": best_err, "restart": restart}, force=True)
    return best_psi if best_psi is not None else problem.random_state(rng)

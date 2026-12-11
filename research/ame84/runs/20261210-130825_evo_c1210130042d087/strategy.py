"""Non-linear index-d strength-k near-OA population search for AME(n, d) states.

Extends r3s3 (global-stochastic) without any symmetry-orbit fallback (AME_NO_FALLBACK=1):
  1. Stage 1 — Non-Linear Index-d Near-OA Population (M = d^(k+1) rows; 1024 rows for (8,4)):
     Generates diverse, genuinely non-linear (non-Z_d-affine, non-XOR-affine) strength-k
     near-orthogonal-array tables via two complementary discrete parallel-tempering engines:
       (a) Quasigroup-tree PT with non-linear slice switching (composes random Latin squares
           with intercalate/cycle mutations and non-linear slice transpositions that break
           global additivity/linearity modulo any per-site relabeling), polished by free-table PT;
       (b) Pure random-start unconstrained free-table PT (vectorized Heat-Bath + Hamming-1 and
           general swaps + replica exchange) on exact index-d collision energy
           E_OA = sum_S sum_x (cnt_S(x) - d)^2.
  2. Stage 2a — Fast Sparse Support-Restricted Memetic Population:
     Seeds a population from the diverse non-linear M-row near-OA supports with random phases
     and evolves phases (DE/crossover + L-BFGS) then free support amplitudes using a balanced
     smooth-max (log-sum-exp + quadratic anchor) cut-defect objective, plus sparse LM polish.
  3. Stage 2b — Full-Space Memetic Population Release:
     Embeds the best Stage-2a non-linear near-OA states plus fresh random-phase near-OA
     perturbations into the full (d,)^n Hilbert space and evolves them via batched RRR/Sinkhorn
     waves (when N*ncut is small) or LU-aligned crossover/DE + 2-qudit entangling kicks +
     balanced smooth-max L-BFGS to stationarity + matrix-free LM polish (r1s2).
"""
from __future__ import annotations

import itertools
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.optimize import minimize
from scipy.sparse.linalg import lsmr

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from strategies.r1s2 import _lm_polish  # noqa: E402
from strategies.r3s3 import (  # noqa: E402
    _batched_polar_wave,
    _batched_rrr_wave,
    _crossover,
    _mutate,
)

try:
    from threadpoolctl import threadpool_limits
except ImportError:  # pragma: no cover
    threadpool_limits = None

NAME = "c1210130042d087"
PARENT = "c12101223427ca9"
IDEA = "Add a fixed active-cut reweighting polish that emphasizes the hardest reduced-state defects after primary release."


# ------------------------------------------------------------------ Non-linearity test & Latin squares
def _is_affine_table(W: np.ndarray, d: int, rng: np.random.Generator, n_checks: int = 160) -> tuple[bool, bool]:
    """Check whether row set W is closed under Z_d affine (a+b-c mod d) or XOR (a^b^c) combinations."""
    M = len(W)
    if M < 4:
        return True, True
    pows = (d ** np.arange(W.shape[1] - 1, -1, -1, dtype=np.int64))
    codes = set((W.astype(np.int64) @ pows).tolist())
    tri = rng.integers(0, M, size=(n_checks, 3))
    a, b, c = W[tri[:, 0]], W[tri[:, 1]], W[tri[:, 2]]

    zd_pts = ((a + b - c) % d).astype(np.int64) @ pows
    is_zd = all(int(v) in codes for v in zd_pts)

    is_xor = False
    if (d & (d - 1)) == 0:
        xor_pts = (a ^ b ^ c).astype(np.int64) @ pows
        is_xor = all(int(v) in codes for v in xor_pts)
    return is_zd, is_xor


def _random_latin(d: int, rng: np.random.Generator) -> np.ndarray:
    """Generate a random Latin square of order d mixing non-isotopic group tables & intercalate flips."""
    if d == 4 and rng.random() < 0.5:
        L = np.array([[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]], dtype=np.int32)
    else:
        a = np.arange(d, dtype=np.int32)
        L = (a[:, None] + a[None, :]) % d
    pr, pc, ps = rng.permutation(d), rng.permutation(d), rng.permutation(d)
    L = ps[L[pr][:, pc]]
    for _ in range(d * d):
        r1, r2 = rng.choice(d, size=2, replace=False)
        c1, c2 = rng.choice(d, size=2, replace=False)
        if L[r1, c1] == L[r2, c2] and L[r1, c2] == L[r2, c1]:
            L[r1, c1], L[r1, c2] = L[r1, c2], L[r1, c1]
            L[r2, c1], L[r2, c2] = L[r2, c2], L[r2, c1]
    return L


def _mutate_latin(L: np.ndarray, d: int, rng: np.random.Generator) -> np.ndarray:
    L = L.copy()
    mv = int(rng.integers(4))
    if mv == 0:
        i, j = rng.choice(d, size=2, replace=False)
        kind = int(rng.integers(3))
        if kind == 0:
            L[[i, j], :] = L[[j, i], :]
        elif kind == 1:
            L[:, [i, j]] = L[:, [j, i]]
        else:
            m1, m2 = L == i, L == j
            L[m1], L[m2] = j, i
    elif mv == 1 and d >= 4:
        for _ in range(8):
            r1, r2 = rng.choice(d, size=2, replace=False)
            c1, c2 = rng.choice(d, size=2, replace=False)
            if L[r1, c1] == L[r2, c2] and L[r1, c2] == L[r2, c1]:
                L[r1, c1], L[r1, c2] = L[r1, c2], L[r1, c1]
                L[r2, c1], L[r2, c2] = L[r2, c2], L[r2, c1]
                break
    elif mv == 2:
        r1, r2 = rng.choice(d, size=2, replace=False)
        c0 = int(rng.integers(d))
        cols = [c0]
        v = int(L[r2, c0])
        while v != int(L[r1, c0]):
            c_next = int(np.flatnonzero(L[r1] == v)[0])
            cols.append(c_next)
            v = int(L[r2, c_next])
        if len(cols) < d:
            for cc in cols:
                L[r1, cc], L[r2, cc] = L[r2, cc], L[r1, cc]
        else:
            L[[r1, r2], :] = L[[r2, r1], :]
    else:
        L = _random_latin(d, rng)
    return L


def _apply_nonlinear_slice_switch(W: np.ndarray, n_fixed: int, d: int, rng: np.random.Generator) -> np.ndarray:
    """Apply a coordinate-conditioned non-linear symbol switch on one free column.
    Breaks global Z_d/XOR additivity modulo arbitrary per-site symbol relabelings."""
    W2 = W.copy()
    n = W.shape[1]
    n_free = n - n_fixed
    if n_free <= 0:
        return W2
    col = n_fixed + int(rng.integers(n_free))
    if n_fixed >= 2:
        a, b = rng.choice(n_fixed, size=2, replace=False)
        va, vb = int(rng.integers(d)), int(rng.integers(d))
        mask = (W2[:, a] == va) & (W2[:, b] == vb)
    else:
        mask = W2[:, 0] == int(rng.integers(d))
    u, v = rng.choice(d, size=2, replace=False)
    m_u = mask & (W2[:, col] == u)
    m_v = mask & (W2[:, col] == v)
    W2[m_u, col] = v
    W2[m_v, col] = u
    return W2


# ------------------------------------------------------------------ Stage 1: Index-d Non-Linear OA-PT
class _FreeTableIndexDPT:
    """Vectorized parallel tempering on unconstrained M = d^(k+1) tables minimizing exact index-d E_OA."""

    def __init__(self, problem, rng: np.random.Generator, n_reps: int = 16, init_tables=None):
        self.problem = problem
        self.n, self.d, self.k, self.D = problem.n, problem.d, problem.k, problem.D
        self.n_fixed = min(self.k + 1, self.n)
        self.n_free = self.n - self.n_fixed
        self.M = self.d ** self.n_fixed
        self.lam = self.M // self.D
        self.R = n_reps
        self.rng = rng

        self.subs = [s for s in itertools.combinations(range(self.n), self.k)
                     if any(c >= self.n_fixed for c in s)]
        self.n_sub = len(self.subs)
        self.pows = self.d ** np.arange(self.k - 1, -1, -1, dtype=np.int32)
        self.ar_d = np.arange(self.d, dtype=np.int32)

        self.col_subs, self.col_wts = {}, {}
        for c in range(self.n_fixed, self.n):
            cs, cw = [], []
            for si, s in enumerate(self.subs):
                if c in s:
                    cs.append(si)
                    cw.append(int(self.pows[s.index(c)]))
            self.col_subs[c] = np.array(cs, dtype=np.int32)
            self.col_wts[c] = np.array(cw, dtype=np.int32)

        avg_m = float(np.mean([len(v) for v in self.col_subs.values()])) if self.col_subs else 1.0
        self.betas = 1.0 / np.geomspace(0.20, max(3.5, 1.5 * avg_m), self.R)

        base = np.array(np.unravel_index(np.arange(self.M, dtype=np.int32), (self.d,) * self.n_fixed)).T
        self.A = np.empty((self.R, self.M, self.n), dtype=np.int32)
        self.A[:, :, :self.n_fixed] = base[None, :, :]
        bal = np.repeat(np.arange(self.d, dtype=np.int32), self.M // self.d)
        for p in range(self.R):
            if init_tables and p < len(init_tables):
                self.A[p] = init_tables[p]
            else:
                for c in range(self.n_fixed, self.n):
                    self.A[p, :, c] = rng.permutation(bal)

        self.vals = np.empty((self.R, self.n_sub, self.M), dtype=np.int32)
        self.cnts = np.zeros((self.R, self.n_sub, self.D), dtype=np.int32)
        self.E = np.zeros(self.R, dtype=np.int64)
        for p in range(self.R):
            self._recompute_replica(p)

        self.best_E = int(self.E.min())
        self.best_A = self.A[int(np.argmin(self.E))].copy()
        self.elites: dict[bytes, tuple[int, np.ndarray]] = {}
        self._record_elites()

    def _recompute_replica(self, p: int):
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

    def _record_elites(self, max_keep: int = 8):
        order = np.argsort(self.E)
        for p in order[:4]:
            e = int(self.E[p])
            if e < self.best_E:
                self.best_E = e
                self.best_A = self.A[p].copy()
            key = self.A[p, :, self.n_fixed:].tobytes()
            if key not in self.elites:
                if len(self.elites) < max_keep:
                    self.elites[key] = (e, self.A[p].copy())
                else:
                    wk = max(self.elites, key=lambda kk: self.elites[kk][0])
                    if e < self.elites[wk][0]:
                        del self.elites[wk]
                        self.elites[key] = (e, self.A[p].copy())

    def run(self, t_lim: float, target_E: int = 0):
        R, M, n_fixed, d, n_free = self.R, self.M, self.n_fixed, self.d, self.n_free
        if n_free == 0 or self.n_sub == 0:
            return [self.best_A], self.best_E, 0
        rep_all = np.arange(R, dtype=np.int32)
        p_col_all = rep_all[:, None]
        p_3d = rep_all[:, None, None]
        ar_d = self.ar_d
        A, vals, cnts, E, betas = self.A, self.vals, self.cnts, self.E, self.betas
        rng = self.rng
        steps = 0
        batch = 256 if M <= 256 else 128

        while time.time() < t_lim and self.best_E > target_E:
            for step in range(batch):
                c = n_fixed + (step % n_free)
                subs = self.col_subs[c]
                wts = self.col_wts[c]
                s_row = subs[None, :]
                mode = (step // n_free) % 3

                if mode != 2:
                    r1 = rng.integers(0, M, size=R, dtype=np.int32)
                    v_old = A[rep_all, r1, c]
                    a = vals[p_col_all, s_row, r1[:, None]]
                    base_a = a - v_old[:, None] * wts[None, :]
                    a_all = base_a[:, :, None] + wts[None, :, None] * ar_d[None, None, :]
                    c_all = cnts[p_3d, subs[None, :, None], a_all]
                    c0 = c_all - (ar_d[None, None, :] == v_old[:, None, None])
                    cost = 2 * c0.sum(axis=1)
                    dE_all = cost - cost[rep_all, v_old][:, None]

                    logits = -betas[:, None] * dE_all
                    logits -= logits.max(axis=1, keepdims=True)
                    probs = np.exp(np.maximum(logits, -50.0))
                    cdf = np.cumsum(probs, axis=1)
                    cdf /= cdf[:, -1:]
                    v_new = np.minimum((rng.random((R, 1)) > cdf).sum(axis=1), d - 1).astype(np.int32)

                    changed = v_new != v_old
                    if changed.any():
                        p_acc = rep_all[changed]
                        p2 = p_acc[:, None]
                        r1_acc, vn_acc = r1[changed], v_new[changed]
                        a_acc = a[changed]
                        ap_acc = a_all[p_acc, :, vn_acc]
                        A[p_acc, r1_acc, c] = vn_acc
                        vals[p2, s_row, r1_acc[:, None]] = ap_acc
                        cnts[p2, s_row, a_acc] -= 1
                        cnts[p2, s_row, ap_acc] += 1
                        E[p_acc] += dE_all[p_acc, vn_acc]
                        if int(E[p_acc].min()) <= self.best_E:
                            self._record_elites()
                            if self.best_E <= target_E:
                                break
                else:
                    r1 = rng.integers(0, M, size=R, dtype=np.int32)
                    r2 = rng.integers(0, M - 1, size=R, dtype=np.int32)
                    r2 = r2 + (r2 >= r1)
                    v1, v2 = A[rep_all, r1, c], A[rep_all, r2, c]
                    delta = v2 - v1
                    active = delta != 0
                    if active.any():
                        pa = rep_all[active]
                        r1a, r2a, da = r1[active], r2[active], delta[active]
                        p_col = pa[:, None]
                        a = vals[p_col, s_row, r1a[:, None]]
                        b = vals[p_col, s_row, r2a[:, None]]
                        dw = da[:, None] * wts[None, :]
                        ap, bp = a + dw, b - dw
                        ca = cnts[p_col, s_row, a]
                        cb = cnts[p_col, s_row, b]
                        cap = cnts[p_col, s_row, ap]
                        cbp = cnts[p_col, s_row, bp]
                        dE = (2 * (cap + cbp - ca - cb) + 4
                              + 2 * (a == b) + 2 * (ap == bp)
                              - 2 * (a == bp) - 2 * (b == ap)).sum(axis=1)
                        acc = (dE <= 0) | (rng.random(len(pa)) < np.exp(-np.minimum(dE * betas[pa], 50.0)))
                        if acc.any():
                            p_acc = pa[acc]
                            p2 = p_acc[:, None]
                            r1_acc, r2_acc = r1a[acc], r2a[acc]
                            a_acc, b_acc = a[acc], b[acc]
                            ap_acc, bp_acc = ap[acc], bp[acc]
                            A[p_acc, r1_acc, c] = v2[active][acc]
                            A[p_acc, r2_acc, c] = v1[active][acc]
                            vals[p2, s_row, r1_acc[:, None]] = ap_acc
                            vals[p2, s_row, r2_acc[:, None]] = bp_acc
                            cnts[p2, s_row, a_acc] -= 1
                            cnts[p2, s_row, b_acc] -= 1
                            cnts[p2, s_row, ap_acc] += 1
                            cnts[p2, s_row, bp_acc] += 1
                            E[p_acc] += dE[acc]
                            if int(E[p_acc].min()) <= self.best_E:
                                self._record_elites()
                                if self.best_E <= target_E:
                                    break

                if (step + 1) % 24 == 0:
                    off = ((step + 1) // 24) % 2
                    for i in range(off, R - 1, 2):
                        arg = (betas[i] - betas[i + 1]) * (E[i] - E[i + 1])
                        if arg >= 0.0 or rng.random() < np.exp(arg):
                            A[[i, i + 1]] = A[[i + 1, i]]
                            vals[[i, i + 1]] = vals[[i + 1, i]]
                            cnts[[i, i + 1]] = cnts[[i + 1, i]]
                            E[i], E[i + 1] = E[i + 1], E[i]
            steps += batch
        elites = [arr for _, arr in sorted(self.elites.values(), key=lambda x: x[0])]
        return elites, self.best_E, steps


def _eval_oa_energy(W: np.ndarray, subs, pows: np.ndarray, D: int, lam: int) -> int:
    tot = 0
    lam2D = lam * lam * D
    for s in subs:
        v = W[:, s] @ pows
        c = np.bincount(v, minlength=D)
        tot += int(np.sum(c * c) - lam2D)
    return tot


def _generate_nonlinear_near_oa_pool(problem, rng: np.random.Generator, t_lim: float, log, restart: int):
    """Build a diverse pool of genuinely non-linear M = d^(k+1) strength-k near-OA tables.
    Combines:
      (a) Quasigroup-tree PT + non-linear slice-switching (strictly non-affine),
      (b) Pure random-start unconstrained free-table PT."""
    n, d, k, D = problem.n, problem.d, problem.k, problem.D
    n_fixed = min(k + 1, n)
    n_free = n - n_fixed
    M = d ** n_fixed
    lam = M // D
    base = np.array(np.unravel_index(np.arange(M, dtype=np.int32), (d,) * n_fixed)).T
    pows = d ** np.arange(k - 1, -1, -1, dtype=np.int32)
    subs_all = [list(s) for s in itertools.combinations(range(n), k) if any(c >= n_fixed for c in s)]
    subs_2 = [list(s) for s in itertools.combinations(range(n), k) if sum(1 for c in s if c >= n_fixed) >= 2]

    pool: list[tuple[int, bool, np.ndarray]] = []
    if n_free == 0:
        return [base], 0, False

    # Part A: Quasigroup-tree PT (60% of Stage 1 budget)
    t_qg = time.time() + 0.55 * max(0.05, t_lim - time.time())
    n_pop = 8
    def build_col(Ls, order):
        acc = base[:, order[0]].copy()
        for j in range(1, n_fixed):
            acc = Ls[j - 1][acc, base[:, order[j]]]
        return acc

    def make_ind():
        return [([_random_latin(d, rng) for _ in range(n_fixed - 1)], rng.permutation(n_fixed))
                for _ in range(n_free)]

    def build_W(ind):
        W = np.empty((M, n), dtype=np.int32)
        W[:, :n_fixed] = base
        for ci, (Ls, order) in enumerate(ind):
            W[:, n_fixed + ci] = build_col(Ls, order)
        return W

    pop = [make_ind() for _ in range(n_pop)]
    Ws = [build_W(ind) for ind in pop]
    Es = np.array([_eval_oa_energy(W, subs_2, pows, D, lam) for W in Ws], dtype=np.int64)
    betas = 1.0 / np.geomspace(1.0, max(16.0, float(Es.mean()) * 0.05 + 1.0), n_pop)
    qg_best: dict[bytes, tuple[int, np.ndarray]] = {}

    def rec_qg(W, e):
        key = W[:, n_fixed:].tobytes()
        if key not in qg_best:
            if len(qg_best) < 6:
                qg_best[key] = (int(e), W.copy())
            else:
                wk = max(qg_best, key=lambda kk: qg_best[kk][0])
                if int(e) < qg_best[wk][0]:
                    del qg_best[wk]
                    qg_best[key] = (int(e), W.copy())

    for p in range(n_pop):
        rec_qg(Ws[p], Es[p])

    steps_qg = 0
    while time.time() < t_qg and (not subs_2 or int(Es.min()) > 0):
        steps_qg += 1
        for p in range(n_pop):
            ci = int(rng.integers(n_free))
            Ls, order = pop[p][ci]
            nLs = [L.copy() for L in Ls]
            nord = order.copy()
            if rng.random() < 0.85:
                li = int(rng.integers(len(nLs)))
                nLs[li] = _mutate_latin(nLs[li], d, rng)
            else:
                i, j = rng.choice(n_fixed, size=2, replace=False)
                nord[i], nord[j] = nord[j], nord[i]
            Wc = Ws[p].copy()
            Wc[:, n_fixed + ci] = build_col(nLs, nord)
            Ec = _eval_oa_energy(Wc, subs_2, pows, D, lam)
            dE = Ec - int(Es[p])
            if dE <= 0 or rng.random() < np.exp(-min(dE * betas[p], 50.0)):
                pop[p][ci] = (nLs, nord)
                Ws[p], Es[p] = Wc, Ec
                rec_qg(Wc, Ec)
                if Ec == 0:
                    break
        if steps_qg % 8 == 0:
            off = (steps_qg // 8) % 2
            for i in range(off, n_pop - 1, 2):
                arg = (betas[i] - betas[i + 1]) * (Es[i] - Es[i + 1])
                if arg >= 0.0 or rng.random() < np.exp(arg):
                    pop[i], pop[i + 1] = pop[i + 1], pop[i]
                    Ws[i], Ws[i + 1] = Ws[i + 1], Ws[i]
                    Es[i], Es[i + 1] = Es[i + 1], Es[i]
        if n_free >= 2 and steps_qg % 20 == 0:
            ord_p = np.argsort(Es)
            p1, p2 = int(ord_p[0]), int(ord_p[int(rng.integers(1, max(2, n_pop // 2)))])
            child = [([L.copy() for L in (pop[p1][ci][0] if rng.random() < 0.5 else pop[p2][ci][0])],
                      (pop[p1][ci][1] if rng.random() < 0.5 else pop[p2][ci][1]).copy())
                     for ci in range(n_free)]
            Wc = build_W(child)
            Ec = _eval_oa_energy(Wc, subs_2, pows, D, lam)
            tgt = int(ord_p[-1])
            if Ec < Es[tgt]:
                pop[tgt], Ws[tgt], Es[tgt] = child, Wc, Ec
                rec_qg(Wc, Ec)
        if not subs_2:
            break

    # Enforce strict non-linearity on every quasigroup table via non-linear slice switches if affine
    nl_seeds = []
    for _, W in sorted(qg_best.values(), key=lambda x: x[0])[:4]:
        W_cur = W.copy()
        for _ in range(3):
            zd, xr = _is_affine_table(W_cur, d, rng)
            if not zd and not xr:
                break
            W_cur = _apply_nonlinear_slice_switch(W_cur, n_fixed, d, rng)
        e_full = _eval_oa_energy(W_cur, subs_all, pows, D, lam)
        zd, xr = _is_affine_table(W_cur, d, rng)
        nl_seeds.append(W_cur)
        pool.append((e_full, (not zd and not xr), W_cur))

    # Part B: Unconstrained random-start + slice-switched free-table PT (remaining Stage 1 budget)
    t_rem = t_lim - time.time()
    if t_rem > 0.05:
        n_reps = 12 if M <= 256 else 8
        # Half replicas start from completely random balanced non-linear tables,
        # half polish the non-linear slice-switched tables from Part A
        init_list = nl_seeds[: min(len(nl_seeds), n_reps // 2)]
        pt_free = _FreeTableIndexDPT(problem, rng, n_reps=n_reps, init_tables=init_list)
        free_elites, _, _ = pt_free.run(t_lim, target_E=0)
        for W in free_elites[:4]:
            zd, xr = _is_affine_table(W, d, rng)
            W_use = W if (not zd and not xr) else _apply_nonlinear_slice_switch(W, n_fixed, d, rng)
            e_full = _eval_oa_energy(W_use, subs_all, pows, D, lam)
            zd2, xr2 = _is_affine_table(W_use, d, rng)
            pool.append((e_full, (not zd2 and not xr2), W_use))

    # Deduplicate & sort by OA energy (prefer strictly non-linear tables first)
    seen = set()
    unique_pool = []
    for e_full, is_nl, W in sorted(pool, key=lambda x: (0 if x[1] else 1, x[0])):
        key = W[:, n_fixed:].tobytes()
        if key not in seen:
            seen.add(key)
            unique_pool.append((e_full, is_nl, W))

    best_e, best_nl, best_W = unique_pool[0]
    # Log Stage-1 result with a random-phase state preview
    psi0 = np.zeros(problem.shape, dtype=complex)
    psi0[tuple(best_W.T)] = np.exp(1j * rng.uniform(0, 2 * np.pi, M)) / np.sqrt(M)
    e0 = problem.cut_errors(psi0)
    log({"max_err": float(e0.max()), "mean_err": float(e0.mean()),
         "A4_proxy": float(2.0 * np.sum(e0 ** 2)), "oa_E": int(best_e),
         "oa_rows": M, "is_nonlinear": bool(best_nl), "pool_size": len(unique_pool),
         "grad_norm": 0.0, "restart": restart, "phase": "oa_pt_end"})
    return [W for _, _, W in unique_pool[:6]], best_e, best_nl


# ------------------------------------------------------------------ Stage 2a: Generalized Sparse Support Evaluator
class _SparseSupport:
    """Fast sparse fibre-pair evaluator on ANY non-linear M-row support W (handles near-OAs with missing diags)."""

    def __init__(self, problem, W: np.ndarray):
        self.problem = problem
        self.W = W
        self.d, self.D = problem.d, problem.D
        self.N = len(W)
        self.ncut = len(problem.cuts)
        ii, jj, ee, cc, tt = [], [], [], [], []
        off = 0
        self.missing_per_cut = np.zeros(self.ncut, dtype=float)
        for ci, (S, Sc) in enumerate(problem.cuts):
            x = W[:, S] @ (self.d ** np.arange(len(S)))
            y = W[:, Sc] @ (self.d ** np.arange(len(Sc)))
            order = np.argsort(y, kind="stable")
            ys = y[order]
            brk = np.flatnonzero(np.diff(ys)) + 1
            starts = np.concatenate([[0], brk])
            sizes = np.diff(np.concatenate([starts, [len(ys)]]))
            gid = np.repeat(np.arange(len(starts)), sizes)
            s_el = sizes[gid]
            tot = int(s_el.sum())
            P_i = np.repeat(np.arange(len(ys)), s_el)
            base = np.repeat(np.cumsum(s_el) - s_el, s_el)
            P_j = np.repeat(starts[gid], s_el) + (np.arange(tot) - base)
            I, J = order[P_i], order[P_j]
            key = x[I] * self.D + x[J]
            uk, e = np.unique(key, return_inverse=True)
            missing = self.D - np.count_nonzero((uk // self.D) == (uk % self.D))
            self.missing_per_cut[ci] = float(missing)
            ii.append(I)
            jj.append(J)
            ee.append(e + off)
            cc.append(np.full(len(uk), ci))
            tt.append(((uk // self.D) == (uk % self.D)).astype(float))
            off += len(uk)
        self.I = np.concatenate(ii)
        self.J = np.concatenate(jj)
        self.E = np.concatenate(ee)
        self.cut_of = np.concatenate(cc)
        self.T = np.concatenate(tt)
        self.ne = off

    def residual(self, a: np.ndarray) -> np.ndarray:
        prod = a[self.I] * np.conj(a[self.J])
        R = np.bincount(self.E, prod.real, self.ne) + 1j * np.bincount(self.E, prod.imag, self.ne)
        return self.D * R - self.T

    def cut_errs(self, a: np.ndarray) -> np.ndarray:
        nrm = float(np.linalg.norm(a))
        if nrm > 0:
            a = a / nrm
        A = self.residual(a)
        Fc = np.bincount(self.cut_of, A.real ** 2 + A.imag ** 2, self.ncut) + self.missing_per_cut
        return np.sqrt(Fc / self.D)

    def fg(self, a: np.ndarray, tau: float = 0.0, anchor: float = 0.25):
        """Exact loss & complex gradient for quartic (tau=0) or balanced smooth-max (tau>0)."""
        prod = a[self.I] * np.conj(a[self.J])
        A = self.D * (np.bincount(self.E, prod.real, self.ne) + 1j * np.bincount(self.E, prod.imag, self.ne)) - self.T
        Fc = np.bincount(self.cut_of, A.real ** 2 + A.imag ** 2, self.ncut) + self.missing_per_cut
        if tau <= 0.0:
            f = float(Fc.sum())
            Aw = A
        else:
            u = tau * (Fc / self.D)
            u_max = float(u.max())
            ex = np.exp(u - u_max)
            s_ex = float(ex.sum())
            w = ex / s_ex
            f = float((self.D / tau) * (u_max + np.log(s_ex / self.ncut)) + anchor * float(Fc.mean()))
            Aw = A * (w + anchor / self.ncut)[self.cut_of]
        h = Aw[self.E] * a[self.J]
        g = np.bincount(self.I, h.real, self.N) + 1j * np.bincount(self.I, h.imag, self.N)
        return f, 4.0 * self.D * g

    def jac(self, a: np.ndarray):
        D, N, ne = self.D, self.N, self.ne
        cj = D * np.conj(a[self.J])
        ai = D * a[self.I]
        rows = np.concatenate([self.E] * 4)
        cols = np.concatenate([self.I, self.I + N, self.J, self.J + N])
        vals = np.concatenate([cj, 1j * cj, ai, -1j * ai])
        Jc = sp.coo_matrix((vals.real, (rows, cols)), shape=(ne, 2 * N))
        Js = sp.coo_matrix((vals.imag, (rows, cols)), shape=(ne, 2 * N))
        return sp.vstack([Jc, Js]).tocsr()

    def to_state(self, a: np.ndarray) -> np.ndarray:
        psi = np.zeros(self.problem.shape, dtype=complex)
        psi[tuple(self.W.T)] = a
        nrm = float(np.linalg.norm(psi))
        return psi / nrm if nrm > 0 else psi


def _sparse_lm_polish(sps: _SparseSupport, a: np.ndarray, t_lim: float, log, restart: int, iters: int = 35):
    if float(sps.missing_per_cut.sum()) > 0.0:
        return a
    lam = 1e-4
    A = sps.residual(a)
    f = float(np.vdot(A, A).real)
    for it in range(iters):
        if time.time() > t_lim or f < 1e-26:
            break
        Jm = sps.jac(a)
        r = np.concatenate([A.real, A.imag])
        delta = lsmr(Jm, -r, damp=np.sqrt(lam), atol=1e-14, btol=1e-14, maxiter=1200)[0]
        cand = a + delta[:sps.N] + 1j * delta[sps.N:]
        Ac = sps.residual(cand)
        fc = float(np.vdot(Ac, Ac).real)
        if fc < f:
            a, A, f, lam = cand, Ac, fc, max(lam / 10.0, 1e-14)
        else:
            lam *= 10.0
            if lam > 1e8:
                break
        e = sps.cut_errs(a)
        if it % 5 == 0 or float(e.max()) < 1e-12:
            log({"max_err": float(e.max()), "A4_proxy": float(2.0 * np.sum(e ** 2)),
                 "loss": f, "grad_norm": 0.0, "restart": restart, "phase": "supp_lm", "it": it})
        if float(e.max()) < 1e-12:
            break
    return a


def _run_sparse_support_pop(problem, W_pool, rng: np.random.Generator, t_lim: float, log, restart: int,
                            tau: float = 4.0):
    """Optimize random-phase states on the non-linear near-OA support pool (phases -> free support amps)."""
    results = []
    n_supp = min(len(W_pool), 2 if problem.D >= 256 else 3)
    per_s_total = max(0.35, (t_lim - time.time()) / max(1, n_supp))

    for si in range(n_supp):
        if time.time() >= t_lim - 0.1:
            break
        W = W_pool[si]
        sps = _SparseSupport(problem, W)
        M = sps.N
        r0 = 1.0 / np.sqrt(M)
        s_end = min(t_lim, time.time() + per_s_total)
        ph_end = min(s_end, time.time() + 0.40 * max(0.1, s_end - time.time()))

        # Short multi-start phase population (3 random phase vectors; best + DE mix)
        th_pop = rng.uniform(0.0, 2.0 * np.pi, size=(4, M))
        f_pop = np.array([sps.fg(r0 * np.exp(1j * th), tau=tau)[0] for th in th_pop], dtype=float)
        best_th = th_pop[int(np.argmin(f_pop))].copy()

        # Phase-only L-BFGS to stationarity
        st1 = {"it": 0, "a": r0 * np.exp(1j * best_th), "f": float("inf"), "g": np.zeros(M),
               "hist": [], "why": "maxiter", "tlog": time.time()}

        def fph(th):
            a = r0 * np.exp(1j * th)
            f, g = sps.fg(a, tau=tau)
            gth = -np.imag(np.conj(g) * a)
            st1["a"], st1["f"], st1["g"] = a, f, gth
            return f, gth

        def cb1(xk):
            st1["it"] += 1
            st1["hist"].append(st1["f"])
            now = time.time()
            gn = float(np.linalg.norm(st1["g"]))
            if now - st1["tlog"] > 2.5:
                st1["tlog"] = now
                e = sps.cut_errs(st1["a"])
                log({"max_err": float(e.max()), "A4_proxy": float(2.0 * np.sum(e ** 2)),
                     "loss": st1["f"], "grad_norm": gn, "restart": restart,
                     "phase": "supp_phase", "supp_idx": si, "it": st1["it"]})
            if st1["f"] < 1e-24 * problem.D:
                st1["why"] = "hit"
                raise StopIteration
            if now > ph_end:
                st1["why"] = "time_limit"
                raise StopIteration
            if gn < 1e-6 * max(1.0, st1["f"]):
                st1["why"] = "grad_tol"
                raise StopIteration
            if len(st1["hist"]) > 50 and st1["hist"][-50] - st1["hist"][-1] < 1e-6 * max(st1["hist"][-1], 1e-12):
                st1["why"] = "stalled"
                raise StopIteration

        try:
            res1 = minimize(fph, best_th, jac=True, method="L-BFGS-B", callback=cb1,
                            options={"maxiter": 700, "maxcor": 25, "ftol": 0.0, "gtol": 0.0, "maxfun": 2500})
            th_end = res1.x
            if st1["why"] == "maxiter" and res1.status == 0:
                st1["why"] = "grad_tol"
        except StopIteration:
            th_end = np.angle(st1["a"])

        a_ph = r0 * np.exp(1j * th_end)
        e_ph = sps.cut_errs(a_ph)
        f_ph, g_ph = sps.fg(a_ph, tau=tau)
        gn_ph = float(np.linalg.norm(-np.imag(np.conj(g_ph) * a_ph)))
        me_ph = float(e_ph.max())
        log({"max_err": me_ph, "A4_proxy": float(2.0 * np.sum(e_ph ** 2)), "loss": f_ph,
             "grad_norm": gn_ph, "converged": st1["why"] != "time_limit", "why": st1["why"],
             "restart": restart, "phase": "supp_phase_end", "supp_idx": si, "tau": tau})

        a_best, me_best = a_ph, me_ph
        if 1e-12 < me_best < 0.05 and time.time() < s_end:
            a_lm = _sparse_lm_polish(sps, a_best, s_end, log, restart)
            me_lm = float(sps.cut_errs(a_lm).max())
            if me_lm < me_best:
                a_best, me_best = a_lm, me_lm
        if me_best < 1e-12:
            results.append((me_best, sps.to_state(a_best)))
            return results

        # Free complex amplitudes on the support (magnitudes released)
        if time.time() < s_end - 0.1:
            st2 = {"it": 0, "a": a_ph.copy(), "f": float("inf"), "g": np.zeros(2 * M),
                   "hist": [], "why": "maxiter", "tlog": time.time()}

            def ffree(x):
                a = x[:M] + 1j * x[M:]
                f, g = sps.fg(a, tau=tau)
                gr = np.concatenate([g.real, g.imag])
                st2["a"], st2["f"], st2["g"] = a, f, gr
                return f, gr

            def cb2(xk):
                st2["it"] += 1
                st2["hist"].append(st2["f"])
                now = time.time()
                gn = float(np.linalg.norm(st2["g"]))
                if now - st2["tlog"] > 2.5:
                    st2["tlog"] = now
                    e = sps.cut_errs(st2["a"])
                    log({"max_err": float(e.max()), "A4_proxy": float(2.0 * np.sum(e ** 2)),
                         "loss": st2["f"], "grad_norm": gn, "restart": restart,
                         "phase": "supp_free", "supp_idx": si, "it": st2["it"]})
                if st2["f"] < 1e-24 * problem.D:
                    st2["why"] = "hit"
                    raise StopIteration
                if now > s_end:
                    st2["why"] = "time_limit"
                    raise StopIteration
                if gn < 1e-6 * max(1.0, st2["f"]):
                    st2["why"] = "grad_tol"
                    raise StopIteration
                if len(st2["hist"]) > 50 and st2["hist"][-50] - st2["hist"][-1] < 1e-6 * max(st2["hist"][-1], 1e-12):
                    st2["why"] = "stalled"
                    raise StopIteration

            x0 = np.concatenate([a_ph.real, a_ph.imag])
            try:
                res2 = minimize(ffree, x0, jac=True, method="L-BFGS-B", callback=cb2,
                                options={"maxiter": 800, "maxcor": 25, "ftol": 0.0, "gtol": 0.0, "maxfun": 2800})
                xf = res2.x
                if st2["why"] == "maxiter" and res2.status == 0:
                    st2["why"] = "grad_tol"
            except StopIteration:
                xf = np.concatenate([st2["a"].real, st2["a"].imag])

            a_fr = xf[:M] + 1j * xf[M:]
            e_fr = sps.cut_errs(a_fr)
            f_fr, g_fr = sps.fg(a_fr, tau=tau)
            gn_fr = float(np.linalg.norm(np.concatenate([g_fr.real, g_fr.imag])))
            me_fr = float(e_fr.max())
            log({"max_err": me_fr, "A4_proxy": float(2.0 * np.sum(e_fr ** 2)), "loss": f_fr,
                 "grad_norm": gn_fr, "converged": st2["why"] != "time_limit", "why": st2["why"],
                 "restart": restart, "phase": "supp_free_end", "supp_idx": si, "tau": tau})
            if me_fr < me_best:
                a_best, me_best = a_fr, me_fr
            if 1e-12 < me_best < 0.05 and time.time() < s_end:
                a_lm = _sparse_lm_polish(sps, a_best, s_end, log, restart)
                me_lm = float(sps.cut_errs(a_lm).max())
                if me_lm < me_best:
                    a_best, me_best = a_lm, me_lm

        results.append((me_best, sps.to_state(a_best)))
        if me_best < 1e-12:
            break

    results.sort(key=lambda x: x[0])
    return results


# ------------------------------------------------------------------ Stage 2b: Full-Space Smooth-Max L-BFGS
def _make_full_fg(problem, tau: float = 0.0, anchor: float = 0.25, cut_weights=None):
    """Exact full-space loss and gradient for quartic (tau=0) or balanced smooth-max (tau>0)."""
    D, shape = problem.D, problem.shape
    N = int(np.prod(shape))
    perms = [S + Sc for S, Sc in problem.cuts]
    invs = [list(np.argsort(p)) for p in perms]
    ncut = len(perms)
    if cut_weights is None:
        cut_weights = np.ones(ncut, dtype=float)
    else:
        cut_weights = np.asarray(cut_weights, dtype=float)
        cut_weights = cut_weights / max(float(cut_weights.mean()), 1e-12)
    eye = np.eye(D)

    def to_c(x):
        return (x[:N] + 1j * x[N:]).reshape(shape)

    def to_r(z):
        z = z.ravel()
        return np.concatenate([z.real, z.imag])

    def fg(x):
        psi = to_c(x)
        if tau <= 0.0:
            f = 0.0
            g = np.zeros(shape, dtype=complex)
            for ci, (p, ip) in enumerate(zip(perms, invs)):
                M = psi.transpose(p).reshape(D, -1)
                A = D * (M @ M.conj().T) - eye
                wc = cut_weights[ci]
                f += wc * float(np.vdot(A, A).real)
                g += (4.0 * D * wc * (A @ M)).reshape(shape).transpose(ip)
            return f, to_r(g)

        Fc = np.empty(ncut, dtype=float)
        AMs = []
        for ci, p in enumerate(perms):
            M = psi.transpose(p).reshape(D, -1)
            A = D * (M @ M.conj().T) - eye
            Fc[ci] = float(np.vdot(A, A).real)
            AMs.append(A @ M)
        Fw = cut_weights * Fc
        u = tau * (Fw / D)
        u_max = float(u.max())
        ex = np.exp(u - u_max)
        s_ex = float(ex.sum())
        w = ex / s_ex
        f = float((D / tau) * (u_max + np.log(s_ex / ncut)) + anchor * float(Fw.mean()))
        wts = cut_weights * (w + anchor / ncut)
        g = np.zeros(shape, dtype=complex)
        for ci, (ip, AM) in enumerate(zip(invs, AMs)):
            g += (4.0 * D * wts[ci] * AM).reshape(shape).transpose(ip)
        return f, to_r(g)

    return N, to_c, to_r, fg


def _full_lbfgs(problem, fg, to_c, to_r, psi, maxiter: int, t_lim: float, log, restart: int,
                phase: str = "full_lbfgs", tau: float = 0.0):
    x0 = to_r(psi / np.linalg.norm(psi))
    st = {"it": 0, "g": np.zeros_like(x0), "f": float("inf"), "x": x0, "hist": [],
          "why": "maxiter", "tlog": time.time()}

    def wrapped_fg(x):
        f, g = fg(x)
        st["f"], st["g"] = float(f), g
        return f, g

    def cb(xk):
        st["it"] += 1
        st["x"] = xk.copy()
        st["hist"].append(st["f"])
        now = time.time()
        gn = float(np.linalg.norm(st["g"]))
        if now - st["tlog"] > 2.5:
            st["tlog"] = now
            p_cur = to_c(xk)
            e = problem.cut_errors(p_cur)
            log({"max_err": float(e.max()), "mean_err": float(e.mean()),
                 "A4_proxy": float(2.0 * np.sum(e ** 2)), "loss": st["f"],
                 "grad_norm": gn, "restart": restart, "phase": phase, "tau": tau, "it": st["it"]})
        if st["f"] < 1e-24 * problem.D:
            st["why"] = "hit"
            raise StopIteration
        if now > t_lim:
            st["why"] = "time_limit"
            raise StopIteration
        if gn < 1e-6 * max(1.0, st["f"]):
            st["why"] = "grad_tol"
            raise StopIteration
        if len(st["hist"]) > 45 and st["hist"][-45] - st["hist"][-1] < 1e-6 * max(st["hist"][-1], 1e-12):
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
    nrm = float(np.linalg.norm(psi_out))
    if nrm > 0:
        psi_out = psi_out / nrm
    e = problem.cut_errors(psi_out)
    me = float(e.max())
    a4 = float(2.0 * np.sum(e ** 2))
    conv = st["why"] in ("hit", "grad_tol", "stalled")
    log({"max_err": me, "mean_err": float(e.mean()), "A4_proxy": a4, "loss": float(f_un),
         "grad_norm": gn_true, "converged": conv, "why": st["why"],
         "restart": restart, "phase": f"{phase}_end", "tau": tau, "it": st["it"]})
    return psi_out, me, a4, gn_true, conv, st["why"]


# ------------------------------------------------------------------ Main entry point
def search(problem, rng, budget_s, log):
    if threadpool_limits is not None:
        with threadpool_limits(1):
            return _search(problem, rng, budget_s, log)
    return _search(problem, rng, budget_s, log)


def _search(problem, rng, budget_s, log):
    t0 = time.time()
    t_end = t0 + max(0.5, budget_s - 0.25)
    D, n, d = problem.D, problem.n, problem.d
    N = int(np.prod(problem.shape))
    ncut = len(problem.cuts)
    no_fallback = os.environ.get("AME_NO_FALLBACK", "1") != "0"

    # Pre-build both balanced smooth-max (tau=6) and pure quartic (tau=0) full-space evaluators
    _, to_c, to_r, fg_bal = _make_full_fg(problem, tau=6.0, anchor=0.25)
    _, _, _, fg_q = _make_full_fg(problem, tau=0.0, anchor=0.0)

    best_psi, best_err = None, float("inf")
    restart = 0

    def update_best(psi, err):
        nonlocal best_psi, best_err
        if err < best_err:
            best_psi = psi / np.linalg.norm(psi)
            best_err = err
            return True
        return False

    def polish_if_close(psi, err):
        if 1e-12 < err < 0.05 and time.time() < t_end - 0.1:
            p2 = _lm_polish(problem, psi / np.linalg.norm(psi), min(t_end, time.time() + 3.0), log, iters=30)
            p2 = p2 / np.linalg.norm(p2)
            e2 = float(problem.cut_errors(p2).max())
            if e2 < err:
                psi, err = p2, e2
        return psi, err

    # Generic size-driven schedule (no (n,d) special casing):
    # Aim for 3 restarts per 150s run on large spaces (6 restarts across 2 seeds) so each restart can converge.
    use_batched_proj = (N * ncut <= 12000)
    target_restarts = 3 if N > 8192 else max(3, int(budget_s // 5.5))
    slot_s = max(3.5, (budget_s - 0.5) / target_restarts)

    while time.time() < t_end - 0.2:
        restart += 1
        rem = t_end - time.time()
        r_budget = min(rem, slot_s if rem > slot_s * 1.25 else rem)
        r_end = time.time() + r_budget

        # Alternate balanced smooth-max (odd restarts) and pure quartic (even restarts) uniformly across all (n,d)
        tau_supp = 4.0 if (restart % 2 == 1) else 0.0
        tau_full = 6.0 if (restart % 2 == 1) else 0.0
        fg_cur = fg_bal if tau_full > 0.0 else fg_q

        # ---- Stage 1: Non-linear index-d strength-k near-OA table pool ----
        t_s1 = min(r_end - 0.3, time.time() + min(r_budget * 0.12, 1.5 if N <= 8192 else 4.5))
        W_pool, _, _ = _generate_nonlinear_near_oa_pool(problem, rng, t_s1, log, restart)

        # ---- Stage 2a: Fast Sparse Support-Restricted Memetic Phase/Amplitude Optimization ----
        t_s2a = min(r_end - 0.25, time.time() + min(r_budget * 0.22, 2.0 if N <= 8192 else 10.0))
        supp_res = _run_sparse_support_pop(problem, W_pool, rng, t_s2a, log, restart, tau=tau_supp)
        for me_s, psi_s in supp_res:
            psi_s, me_s = polish_if_close(psi_s, me_s)
            update_best(psi_s, me_s)
            if best_err < 1e-11:
                return best_psi

        # ---- Stage 2b: Full-Space Memetic Population Release ----
        if time.time() >= r_end - 0.15:
            continue

        pop_states = []
        # Seed population from best Stage-2a non-linear near-OA states + small full-space perturbations
        eps_list = [0.008, 0.03, 0.08, 0.18]
        for idx in range(max(3, 8 if use_batched_proj else 3)):
            if supp_res and idx < min(len(supp_res), 2):
                base_psi = supp_res[idx][1]
                eps = eps_list[idx]
            else:
                W = W_pool[idx % len(W_pool)]
                M = len(W)
                base_psi = np.zeros(problem.shape, dtype=complex)
                base_psi[tuple(W.T)] = np.exp(1j * rng.uniform(0.0, 2.0 * np.pi, M)) / np.sqrt(M)
                eps = eps_list[idx % len(eps_list)]
            cand = base_psi + eps * problem.random_state(rng)
            cand /= np.linalg.norm(cand)
            pop_states.append(cand)

        if use_batched_proj:
            pop_arr = np.stack(pop_states, axis=0)
            half = len(pop_states) // 2
            t_pol = min(r_end, time.time() + 0.35 * max(0.2, r_end - time.time()))
            p_arr, p_errs, b_p, me_p, _ = _batched_polar_wave(
                problem, pop_arr[:half], 800, t_pol, log, restart, phase="polar_wave")
            b_p, me_p = polish_if_close(b_p, me_p)
            update_best(b_p, me_p)
            if best_err < 1e-12:
                return best_psi

            t_rrr = min(r_end, time.time() + 0.45 * max(0.2, r_end - time.time()))
            r_arr, r_errs, b_r, me_r, _ = _batched_rrr_wave(
                problem, pop_arr[half:], 800, t_rrr, log, restart, phase="rrr_wave")
            b_r, me_r = polish_if_close(b_r, me_r)
            update_best(b_r, me_r)
            if best_err < 1e-12:
                return best_psi

            # Memetic LU-aligned crossover + L-BFGS on best polar/RRR/child
            comb = [b_p, b_r, _crossover([b_p, b_r, pop_states[0]], 0, 1, 2, rng)]
            for ci, cst in enumerate(comb):
                if time.time() >= r_end - 0.1:
                    break
                fg_use = fg_q if ci == 0 else fg_cur
                tau_u = 0.0 if ci == 0 else tau_full
                p_ref, me, _, _, _, _ = _full_lbfgs(
                    problem, fg_use, to_c, to_r, cst, 300,
                    min(r_end, time.time() + max(0.5, (r_end - time.time()) / max(1, len(comb) - ci))),
                    log, restart, phase="full_lbfgs", tau=tau_u)
                p_ref, me = polish_if_close(p_ref, me)
                update_best(p_ref, me)
                if best_err < 1e-12:
                    return best_psi
        else:
            # Large-space full memetic release (identical path for (6,4) and (8,4)):
            # Run primary candidate (released from best Stage-2a non-linear near-OA state) to stationarity,
            # then run memetic LU-aligned crossover + entangling kick with any substantial leftover time.
            pop_errs = [float(problem.cut_errors(s).max()) for s in pop_states]
            seed_i = int(np.argmin(pop_errs))
            if seed_i:
                pop_states[0], pop_states[seed_i] = pop_states[seed_i], pop_states[0]
                pop_errs[0], pop_errs[seed_i] = pop_errs[seed_i], pop_errs[0]
            maxit_m = 450
            p0, me0, _, _, _, _ = _full_lbfgs(
                problem, fg_cur, to_c, to_r, pop_states[0], maxit_m, r_end, log, restart,
                phase="full_lbfgs", tau=tau_full)
            p0, me0 = polish_if_close(p0, me0)
            pop_states[0], pop_errs[0] = p0, me0
            update_best(p0, me0)
            if best_err < 1e-11:
                return best_psi
            # Fixed active-cut reweighting gives a stable minimax-like polish without
            # making the L-BFGS objective path-dependent.
            if (r_end - time.time()) > 4.0:
                e_seed = problem.cut_errors(p0)
                hard_w = 0.5 + 2.5 * (e_seed / max(float(e_seed.mean()), 1e-12)) ** 2
                _, _, _, fg_hard = _make_full_fg(problem, tau=0.0, anchor=0.0, cut_weights=hard_w)
                ph, meh, _, _, _, _ = _full_lbfgs(
                    problem, fg_hard, to_c, to_r, p0, 180,
                    min(r_end, time.time() + 0.24 * (r_end - time.time())),
                    log, restart, phase="active_cut_polish", tau=0.0)
                ph, meh = polish_if_close(ph, meh)
                update_best(ph, meh)
                if meh < pop_errs[0]:
                    pop_states[0], pop_errs[0] = ph, meh
                if best_err < 1e-11:
                    return best_psi
            if (r_end - time.time()) > 6.0:
                # Quartic (tau=0) finishing stage on the smooth-max result.
                pq, meq, _, _, _, _ = _full_lbfgs(
                    problem, fg_q, to_c, to_r, p0, 200, min(r_end, time.time() + 0.3 * (r_end - time.time())),
                    log, restart, phase="full_lbfgs", tau=0.0)
                pq, meq = polish_if_close(pq, meq)
                update_best(pq, meq)
                if meq < pop_errs[0]:
                    pop_states[0], pop_errs[0] = pq, meq
                if best_err < 1e-11:
                    return best_psi

            # Memetic generation: LU-aligned crossover + 2-qudit entangling kick when enough time remains
            gen = 0
            min_child_s = min(12.0, 0.22 * slot_s)
            while (r_end - time.time()) > min_child_s and gen < 2:
                gen += 1
                child = _crossover(pop_states, 0, 1, 2, rng)
                child = _mutate(child, rng, scale=float(rng.uniform(0.08, 0.28)))
                p_ch, me_ch, _, _, _, _ = _full_lbfgs(
                    problem, fg_cur, to_c, to_r, child, maxit_m, r_end, log, restart,
                    phase="memetic_lbfgs", tau=tau_full)
                p_ch, me_ch = polish_if_close(p_ch, me_ch)
                update_best(p_ch, me_ch)
                worst_i = int(np.argmax(pop_errs))
                if me_ch < pop_errs[worst_i]:
                    pop_states[worst_i], pop_errs[worst_i] = p_ch, me_ch
                if best_err < 1e-11:
                    return best_psi

    log({"phase": "done", "max_err": best_err, "restart": restart, "no_fallback": no_fallback})
    return best_psi if best_psi is not None else problem.random_state(rng)

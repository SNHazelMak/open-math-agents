"""Population-based global stochastic search for AME(n, d) states.

Two-stage generic (n, d) global-stochastic architecture:
  1. Compact Combinatorial Parallel Tempering + Crossover (Stage 1):
     Searches balanced D x (n-k) orthogonal-array tables (D = d^k, k = n//2) using vectorized
     parallel tempering (replica exchange across a geometric temperature ladder) + column crossover
     on the exact k-marginal collision energy E_OA = sum_{|S|=k} sum_x (count_S(x) - 1)^2.
     Exact E_OA = 0 yields an exact AME(n, d) state immediately; otherwise produces a diverse elite
     pool of minimum-defect near-OA supports (works for any d, including composite d=6).
  2. Memetic Evolutionary State Population (Stage 2):
     Evolves a population of quantum states seeded from the near-OA elite pool (at varied phases and
     perturbation scales) plus random states. Uses single-site local-unitary (LU) Procrustes alignment
     before state crossover (spherical blend, LU-aligned Differential Evolution, coordinate/phase
     crossover), multi-scale stochastic mutations (2-qudit entangling kicks, amplitude sharpening,
     fresh near-OA immigrants), diversity-preserving elitism + hot-slot Metropolis acceptance, and
     hybrid Sinkhorn/polar + L-BFGS (+ matrix-free LM polish from r1s2) memetic local search.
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

try:
    from threadpoolctl import threadpool_limits
except ImportError:  # pragma: no cover
    threadpool_limits = None

NAME = "r3s3"
PARENT = "r1s2"
IDEA = ("Two-stage population global search: vectorized parallel tempering + crossover on D x (n-k) "
        "near-OA supports, followed by memetic evolutionary population with LU-aligned crossover/DE, "
        "2-qudit entangling mutations, and hybrid polar/L-BFGS+LM refinement.")


# ------------------------------------------------------------------ Stage 1: Discrete OA Parallel Tempering
class _OAParallelTempering:
    """Vectorized parallel tempering + column crossover on balanced D x (n-k) arrays."""

    def __init__(self, problem, rng, n_replicas=32):
        self.problem = problem
        self.n, self.d, self.k, self.D = problem.n, problem.d, problem.k, problem.D
        self.n_free = self.n - self.k
        self.R = n_replicas
        self.rng = rng

        # All k-subsets containing at least one free column (>= k).
        all_subs = [s for s in itertools.combinations(range(self.n), self.k) if any(c >= self.k for c in s)]
        self.subs = all_subs
        self.n_sub = len(all_subs)
        pows = self.d ** np.arange(self.k - 1, -1, -1, dtype=np.int32)
        self.pows = pows

        # For each free column c, precompute affected subset indices and digit weights.
        self.col_subs = {}
        self.col_wts = {}
        for c in range(self.k, self.n):
            cs, cw = [], []
            for si, s in enumerate(all_subs):
                if c in s:
                    cs.append(si)
                    cw.append(int(pows[s.index(c)]))
            self.col_subs[c] = np.array(cs, dtype=np.int32)
            self.col_wts[c] = np.array(cw, dtype=np.int32)

        # Geometric temperature ladder scaled to typical swap sensitivity.
        avg_m = float(np.mean([len(v) for v in self.col_subs.values()])) if self.col_subs else 1.0
        t_min = 0.15
        t_max = max(4.0, 1.5 * avg_m)
        temps = np.geomspace(t_min, t_max, self.R)
        self.betas = 1.0 / temps

        # Initialize arrays: first k columns fixed to all D tuples; free columns balanced permutations.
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
        self.elite = {}  # hash -> (E, A)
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

    def _record_elites(self, max_elites=16):
        order = np.argsort(self.E)
        for p in order[:4]:
            e = int(self.E[p])
            if e < self.best_E:
                self.best_E = e
                self.best_A = self.A[p].copy()
            key = self.A[p, :, self.k:].tobytes()
            if key not in self.elite:
                if len(self.elite) < max_elites:
                    self.elite[key] = (e, self.A[p].copy())
                else:
                    worst_k = max(self.elite, key=lambda k: self.elite[k][0])
                    if e < self.elite[worst_k][0]:
                        del self.elite[worst_k]
                        self.elite[key] = (e, self.A[p].copy())

    def step_batch(self, n_steps=200):
        R, D, k, n_free = self.R, self.D, self.k, self.n_free
        if n_free == 0 or self.n_sub == 0:
            return
        rep_all = np.arange(R, dtype=np.int32)
        A, vals, cnts, E, betas = self.A, self.vals, self.cnts, self.E, self.betas
        rng = self.rng

        for step in range(n_steps):
            c = k + (step % n_free)
            subs = self.col_subs[c]
            wts = self.col_wts[c]
            r1 = rng.integers(0, D, size=R)
            r2 = rng.integers(0, D - 1, size=R)
            r2 = r2 + (r2 >= r1)

            v1 = A[rep_all, r1, c]
            v2 = A[rep_all, r2, c]
            delta = v2 - v1
            active = delta != 0
            if not active.any():
                continue

            pa = rep_all[active]
            r1a, r2a, da = r1[active], r2[active], delta[active]
            p_col = pa[:, None]
            s_row = subs[None, :]
            a = vals[p_col, s_row, r1a[:, None]]
            b = vals[p_col, s_row, r2a[:, None]]
            dw = da[:, None] * wts[None, :]
            ap = a + dw
            bp = b - dw

            ca = cnts[p_col, s_row, a]
            cb = cnts[p_col, s_row, b]
            cap = cnts[p_col, s_row, ap]
            cbp = cnts[p_col, s_row, bp]

            dE_sub = (2 * (cap + cbp - ca - cb) + 4
                      + 2 * (a == b) + 2 * (ap == bp)
                      - 2 * (a == bp) - 2 * (b == ap))
            dE = dE_sub.sum(axis=1)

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

            # Replica exchange every 20 steps
            if (step + 1) % 20 == 0:
                offset = ((step + 1) // 20) % 2
                for i in range(offset, R - 1, 2):
                    arg = (betas[i] - betas[i + 1]) * (E[i] - E[i + 1])
                    if arg >= 0.0 or rng.random() < np.exp(arg):
                        A[[i, i + 1]] = A[[i + 1, i]]
                        vals[[i, i + 1]] = vals[[i + 1, i]]
                        cnts[[i, i + 1]] = cnts[[i + 1, i]]
                        E[i], E[i + 1] = E[i + 1], E[i]

            # Evolutionary column crossover every 100 steps
            if n_free >= 2 and (step + 1) % 100 == 0:
                order = np.argsort(E)
                p1, p2_idx = int(order[0]), int(order[int(rng.integers(1, max(2, R // 3)))])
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

    def run(self, t_lim, log, restart):
        tlog = time.time()
        sweeps = 0
        no_imp = 0
        prev_best = self.best_E
        batch = 400 if self.D <= 64 else 100
        while time.time() < t_lim and self.best_E > 0:
            self.step_batch(batch)
            sweeps += batch
            if self.best_E < prev_best:
                prev_best = self.best_E
                no_imp = 0
            else:
                no_imp += batch
            now = time.time()
            if now - tlog > 2.5:
                tlog = now
                psi = self.array_to_state(self.best_A)
                m = self.problem.metrics(psi)
                e_cuts = self.problem.cut_errors(psi)
                log({"max_err": m["max_err"], "mean_err": m["mean_err"],
                     "A4_proxy": float(2.0 * np.sum(e_cuts ** 2)), "oa_E": int(self.best_E),
                     "oa_sweeps": sweeps, "grad_norm": 0.0, "restart": restart, "phase": "oa_pt"})
            # Stop early if converged to a clear discrete floor for small D
            if self.D <= 36 and no_imp >= 6000:
                break
            if self.D <= 64 and no_imp >= 12000:
                break
        self._record_elites()
        elites = sorted(self.elite.values(), key=lambda x: x[0])
        return [arr for _, arr in elites], self.best_E, sweeps

    def array_to_state(self, Arr, phases=None):
        psi = np.zeros(self.problem.shape, dtype=complex)
        idx = tuple(Arr[:, j] for j in range(self.n))
        vals = np.ones(self.D, dtype=complex) if phases is None else np.exp(1j * phases)
        np.add.at(psi, idx, vals)
        nrm = np.linalg.norm(psi)
        return psi / nrm if nrm > 0 else psi


# ------------------------------------------------------------------ Stage 2: Quantum state operators & Memetic EA
def _lu_align(psi_ref, psi_mov, sweeps=2):
    """Align psi_mov to psi_ref by local unitaries U_0 (x) ... (x) U_{n-1} and global phase.
    Preserves all bipartite cut errors identically."""
    n = psi_ref.ndim
    d = psi_ref.shape[0]
    cur = psi_mov.copy()
    for _ in range(sweeps):
        for ax in range(n):
            A = np.moveaxis(psi_ref, ax, 0).reshape(d, -1)
            B = np.moveaxis(cur, ax, 0).reshape(d, -1)
            C = A @ B.conj().T
            U, _, Vh = np.linalg.svd(C)
            W = U @ Vh
            cur = np.moveaxis(np.tensordot(W, cur, axes=([1], [ax])), 0, ax)
    ov = np.vdot(cur, psi_ref)
    if abs(ov) > 1e-14:
        cur = cur * (ov / abs(ov))
    return cur


def _apply_two_site_kick(psi, rng, sigma):
    """Apply exp(i * sigma * H) to a random pair of sites (i, j)."""
    n, d = psi.ndim, psi.shape[0]
    i, j = rng.choice(n, size=2, replace=False)
    i, j = int(i), int(j)
    A = rng.normal(size=(d * d, d * d)) + 1j * rng.normal(size=(d * d, d * d))
    H = (A + A.conj().T) / (2.0 * np.sqrt(d * d))
    U = expm(1j * sigma * H).reshape(d, d, d, d)
    rest = [ax for ax in range(n) if ax not in (i, j)]
    perm = [i, j] + rest
    inv = np.argsort(perm)
    T = psi.transpose(perm).reshape(d * d, -1)
    out = (U.reshape(d * d, d * d) @ T).reshape(psi.shape).transpose(inv)
    return out / np.linalg.norm(out)


def _crossover(pop_states, idx_a, idx_b, idx_c, rng):
    """LU-aligned state recombination (spherical blend, DE/1, or coordinate/phase crossover)."""
    pa = pop_states[idx_a]
    pb = _lu_align(pa, pop_states[idx_b], sweeps=2)
    op = int(rng.integers(3))
    if op == 0:
        # Geodesic / spherical blend
        alpha = float(rng.uniform(0.15, 0.85))
        child = (1.0 - alpha) * pa + alpha * pb
    elif op == 1:
        # LU-aligned Differential Evolution mutation
        pc = _lu_align(pa, pop_states[idx_c], sweeps=1)
        F = float(rng.uniform(0.3, 0.85))
        child = pa + F * (pb - pc)
    else:
        # Coordinate or magnitude-phase crossover
        if rng.random() < 0.5:
            mask = rng.random(pa.shape) < float(rng.uniform(0.25, 0.75))
            child = np.where(mask, pa, pb)
        else:
            child = np.abs(pa) * np.exp(1j * np.angle(pb))
    nrm = np.linalg.norm(child)
    return child / nrm if nrm > 1e-12 else pa.copy()


def _mutate(psi, rng, scale):
    """Multi-mode stochastic mutation preserving unit norm."""
    r = rng.random()
    if r < 0.45:
        # Random 2-qudit entangling unitary kick
        return _apply_two_site_kick(psi, rng, scale)
    elif r < 0.80:
        # Gaussian perturbation in Hilbert space
        noise = rng.normal(size=psi.shape) + 1j * rng.normal(size=psi.shape)
        noise /= np.linalg.norm(noise)
        out = psi + scale * noise
        return out / np.linalg.norm(out)
    else:
        # Amplitude sharpening / sparsification + small noise to escape flat glassy bulk
        gamma = float(rng.uniform(1.1, 1.45))
        mag = np.abs(psi) ** gamma
        out = mag * np.exp(1j * np.angle(psi))
        nrm = np.linalg.norm(out)
        if nrm > 1e-12:
            out /= nrm
        noise = rng.normal(size=psi.shape) + 1j * rng.normal(size=psi.shape)
        noise /= np.linalg.norm(noise)
        out = out + (0.25 * scale) * noise
        return out / np.linalg.norm(out)


def _polar_burst(problem, psi, n_sweeps, t_lim, rng=None, tol=1e-12):
    """Fast alternating polar projections (Sinkhorn map) across all cuts."""
    D, shape = problem.D, problem.shape
    sD = 1.0 / np.sqrt(D)
    perms = [S + Sc for S, Sc in problem.cuts]
    invs = [list(np.argsort(p)) for p in perms]
    cur = psi / np.linalg.norm(psi)
    eye = np.eye(D)
    best, best_err = cur, float("inf")
    prev_err = float("inf")
    for sw in range(n_sweeps):
        if time.time() > t_lim:
            break
        order = range(len(perms)) if (rng is None or sw % 2 == 0) else rng.permutation(len(perms))
        for idx in order:
            p, ip = perms[idx], invs[idx]
            M = cur.transpose(p).reshape(D, -1)
            U, _, Vh = np.linalg.svd(M, full_matrices=False)
            cur = ((U @ Vh) * sD).reshape(shape).transpose(ip)
        if (sw + 1) % 10 == 0 or sw == n_sweeps - 1:
            e = problem.cut_errors(cur)
            me = float(e.max())
            if me < best_err:
                best, best_err = cur.copy(), me
            if me < tol:
                return best, best_err, True
            if sw >= 40 and abs(prev_err - me) < 1e-7 * max(me, 1e-6):
                # Early exit on Sinkhorn fixed point / plateau
                break
            prev_err = me
    return best, best_err, False


def _lbfgs_refine(problem, fg, to_c, to_r, psi, maxiter, t_lim, log=None, restart=0):
    """Run L-BFGS up to maxiter or t_lim, returning (psi, max_err, A4_proxy, loss, grad_norm, converged, why)."""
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
        if log is not None and now - st["tlog"] > 3.0:
            st["tlog"] = now
            p_cur = to_c(xk)
            e = problem.cut_errors(p_cur)
            log({"max_err": float(e.max()), "mean_err": float(e.mean()),
                 "A4_proxy": float(2.0 * np.sum(e ** 2)), "loss": st["f"],
                 "grad_norm": float(np.linalg.norm(st["g"])), "restart": restart,
                 "phase": "lbfgs", "it": st["it"]})
        if st["f"] < 1e-24 * problem.D:
            st["why"] = "hit"
            raise StopIteration
        if now > t_lim:
            st["why"] = "time_limit"
            raise StopIteration
        if float(np.linalg.norm(st["g"])) < 1e-7 * max(1.0, st["f"]):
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

    psi_out = to_c(x)
    nrm = np.linalg.norm(psi_out)
    if nrm > 0:
        psi_out = psi_out / nrm
    f, g = fg(to_r(psi_out))
    e = problem.cut_errors(psi_out)
    me = float(e.max())
    a4 = float(2.0 * np.sum(e ** 2))
    gn = float(np.linalg.norm(g))
    conv = st["why"] in ("hit", "grad_tol", "stalled")
    return psi_out, me, a4, float(f), gn, conv, st["why"]


def _memetic_refine(problem, fg, to_c, to_r, psi, t_lim, log, restart, polar_first=True):
    """Hybrid Sinkhorn/polar + L-BFGS (+ LM polish) refinement for a population member."""
    N = int(np.prod(problem.shape))
    ncut = len(problem.cuts)
    cur = psi / np.linalg.norm(psi)
    # Polar/Sinkhorn is very fast when N*ncut is moderate (e.g. (4,6), (4,4), (6,4)).
    if polar_first and N * ncut <= 60000 and time.time() < t_lim:
        n_sw = 250 if N * ncut <= 6000 else 60
        t_pol = min(t_lim, time.time() + max(0.4, 0.45 * (t_lim - time.time())))
        cur, me_p, hit = _polar_burst(problem, cur, n_sw, t_pol)
        if hit:
            f, g = fg(to_r(cur))
            e = problem.cut_errors(cur)
            return cur, float(e.max()), float(2.0 * np.sum(e ** 2)), float(f), float(np.linalg.norm(g)), True, "polar_hit"
        # If polar dropped error very close to 0, give it a second quick burst!
        if me_p < 0.05 and time.time() < t_lim:
            cur, me_p, hit = _polar_burst(problem, cur, n_sw * 2, min(t_lim, time.time() + 1.5))
            if hit:
                f, g = fg(to_r(cur))
                e = problem.cut_errors(cur)
                return cur, float(e.max()), float(2.0 * np.sum(e ** 2)), float(f), float(np.linalg.norm(g)), True, "polar_hit"

    maxiter = 250 if N <= 4096 else 80
    cur, me, a4, f, gn, conv, why = _lbfgs_refine(problem, fg, to_c, to_r, cur, maxiter, t_lim, log=log, restart=restart)
    if 1e-12 < me < 2e-2 and time.time() < t_lim:
        # Try polar burst first if small (cheap), then LM polish
        if N * ncut <= 10000:
            p2, me2, _ = _polar_burst(problem, cur, 300, min(t_lim, time.time() + 1.0))
            if me2 < me:
                cur, me = p2, me2
        if 1e-12 < me < 2e-2 and time.time() < t_lim:
            cur = _lm_polish(problem, cur, min(t_lim, time.time() + 3.0), log, iters=25)
            cur = cur / np.linalg.norm(cur)
            f, g = fg(to_r(cur))
            e = problem.cut_errors(cur)
            me, a4, gn = float(e.max()), float(2.0 * np.sum(e ** 2)), float(np.linalg.norm(g))
            if me < 1e-12:
                conv, why = True, "lm_hit"
    return cur, me, a4, f, gn, conv, why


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

    # Population sizing adapts cleanly to state dimension N
    pop_size = 10 if N <= 4096 else 5
    per_eval_s = 1.2 if N <= 2000 else (2.5 if N <= 5000 else 18.0)

    while time.time() < t_end - 0.15:
        restart += 1
        rem = t_end - time.time()

        # ---- Stage 1: Compact combinatorial PT on D x (n-k) near-OA supports ----
        # Skip discrete OA PT if D is tiny (e.g. d=2, n=4) or if D is huge (> 512)
        elites = []
        best_oa_E = None
        if 4 <= D <= 512 and (n - problem.k) >= 1 and rem > 0.5:
            n_rep = 32 if D <= 64 else 24
            pt = _OAParallelTempering(problem, rng, n_replicas=n_rep)
            pt_budget = min(rem * 0.28, 3.5 if D <= 64 else 8.0)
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

        # ---- Stage 2: Memetic Evolutionary Population ----
        # Build diverse initial population from near-OA elites + random states
        pop = []  # list of dicts: {psi, err, a4, f, gn, conv}
        eps_grid = [0.01, 0.04, 0.10, 0.22, 0.40, 0.02, 0.08, 0.18]
        for idx in range(pop_size):
            if time.time() >= t_end - 0.1:
                break
            if elites and idx < max(2, int(0.75 * pop_size)):
                arr = elites[idx % len(elites)]
                use_phases = (idx % 3 == 2)
                phases = rng.uniform(0, 2 * np.pi, D) if use_phases else None
                base_psi = pt.array_to_state(arr, phases=phases)
                eps = eps_grid[idx % len(eps_grid)]
                noise = problem.random_state(rng)
                if idx % 4 == 1:
                    # Also try small real perturbation (useful for real/block near-OAs)
                    noise = noise.real.astype(complex)
                    noise /= np.linalg.norm(noise)
                cand = base_psi + eps * noise
                cand /= np.linalg.norm(cand)
                polar_first = (idx % 2 == 0)
            else:
                cand = problem.random_state(rng)
                polar_first = (idx % 2 == 0)

            t_lim = min(t_end, time.time() + min(per_eval_s, max(0.3, (t_end - time.time()) / 2)))
            cur, me, a4, f, gn, conv, why = _memetic_refine(
                problem, fg, to_c, to_r, cand, t_lim, log, restart, polar_first=polar_first)
            pop.append({"psi": cur, "err": me, "a4": a4, "f": f, "gn": gn, "conv": conv, "why": why})
            improved = update_best(cur, me)
            emit({"max_err": me, "A4_proxy": a4, "loss": f, "grad_norm": gn,
                  "converged": conv, "why": why, "restart": restart, "phase": "init_pop", "idx": idx},
                 force=improved or (idx == pop_size - 1))
            if best_err < 1e-12:
                return best_psi

        if not pop:
            break

        # Evolve population for a cycle (or until time limit / stagnation -> fresh restart)
        gen = 0
        stagnant_gens = 0
        cycle_best = min(ind["err"] for ind in pop)
        cycle_end = min(t_end, time.time() + max(budget_s * 0.45, 5.0))
        mut_scales = np.geomspace(0.03, 0.75, max(len(pop), 2))

        while time.time() < cycle_end - 0.15 and time.time() < t_end - 0.15:
            gen += 1
            pop.sort(key=lambda ind: ind["err"])
            states = [ind["psi"] for ind in pop]
            n_pop = len(pop)

            # Produce offspring via LU-aligned crossover/DE + mutation + occasional fresh immigrant
            n_off = max(2, min(4, n_pop // 2))
            improved_gen = False
            for o in range(n_off):
                if time.time() >= cycle_end - 0.1 or time.time() >= t_end - 0.1:
                    break
                if elites and o == n_off - 1 and gen % 2 == 0:
                    # Fresh perturbed near-OA immigrant with random phases/noise
                    arr = elites[int(rng.integers(len(elites)))]
                    phases = rng.uniform(0, 2 * np.pi, D) if rng.random() < 0.5 else None
                    base = pt.array_to_state(arr, phases=phases)
                    eps = float(10 ** rng.uniform(-2.3, -0.4))
                    cand = base + eps * problem.random_state(rng)
                    cand /= np.linalg.norm(cand)
                    src = "immigrant"
                else:
                    # Tournament parent selection (biased toward better fitness)
                    def pick():
                        i1, i2 = int(rng.integers(n_pop)), int(rng.integers(n_pop))
                        return i1 if pop[i1]["err"] <= pop[i2]["err"] else i2

                    ia = pick()
                    ib = pick()
                    if ib == ia and n_pop > 1:
                        ib = (ia + int(rng.integers(1, n_pop))) % n_pop
                    ic = int(rng.integers(n_pop))

                    if n_pop >= 2 and rng.random() < 0.65:
                        cand = _crossover(states, ia, ib, ic, rng)
                        src = "crossover"
                    else:
                        cand = states[ia].copy()
                        src = "mutate"

                    if rng.random() < 0.85:
                        scale = float(mut_scales[int(rng.integers(len(mut_scales)))])
                        cand = _mutate(cand, rng, scale)

                t_lim = min(t_end, time.time() + per_eval_s)
                polar_first = (o % 2 == 0)
                cur, me, a4, f, gn, conv, why = _memetic_refine(
                    problem, fg, to_c, to_r, cand, t_lim, log, restart, polar_first=polar_first)
                child = {"psi": cur, "err": me, "a4": a4, "f": f, "gn": gn, "conv": conv, "why": why}

                if update_best(cur, me):
                    improved_gen = True
                if me < cycle_best - 1e-5:
                    cycle_best = me
                    improved_gen = True

                # Diversity-aware elitism + hot exploration slot (last slot uses Metropolis)
                is_dup = any(abs(me - ind["err"]) < 1e-5 and abs(np.vdot(cur, _lu_align(cur, ind["psi"], 1))) > 0.995
                             for ind in pop)
                if not is_dup:
                    if me < pop[-2]["err"] if n_pop >= 2 else me < pop[-1]["err"]:
                        # Replace worst non-hot slot
                        slot = n_pop - 2 if n_pop >= 3 else n_pop - 1
                        pop[slot] = child
                    elif n_pop >= 3:
                        # Hot exploration slot (Parallel-Tempering-style Metropolis acceptance)
                        T_hot = max(0.05 * pop[0]["f"], 1e-3)
                        df = f - pop[-1]["f"]
                        if df < 0 or rng.random() < np.exp(-df / T_hot):
                            pop[-1] = child

                emit({"max_err": me, "best_err": best_err, "A4_proxy": a4, "loss": f, "grad_norm": gn,
                      "converged": conv, "why": why, "restart": restart, "gen": gen, "src": src,
                      "phase": "memetic"}, force=improved_gen or (o == n_off - 1))

                if best_err < 1e-12:
                    return best_psi

            if improved_gen:
                stagnant_gens = 0
            else:
                stagnant_gens += 1
                if stagnant_gens >= 4:
                    break  # trigger fresh restart with new PT near-OA pool

    emit({"phase": "done", "max_err": best_err, "restart": restart}, force=True)
    return best_psi if best_psi is not None else problem.random_state(rng)

"""Break concentrated cut defects with entangling kicks and a smooth max loss."""
import itertools
import math
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp
from threadpoolctl import threadpool_limits

from engine import core
from strategies.r1s2 import _lm_polish
from strategies.r1s3 import _GF, _prime_power
from strategies.r2s3 import _seed_pool

NAME = "r3s2"
PARENT = "r2s3"
IDEA = "Kick parent near-stabilizers with defect-targeted two-site gates, then minimize smooth max cut error on the sphere."

_SOURCE = Path(core.__file__).resolve().parents[1] / "runs" / "20261209-213113_r2s3"
_ANCHOR = 0.14


class _ModRing:
    def __init__(self, d):
        self.q = d
        x = np.arange(d)
        self.add_t = (x[:, None] + x) % d
        self.mul_t = (x[:, None] * x) % d


class _Loss:
    def __init__(self, problem, pool):
        self.problem = problem
        self.pool = pool
        self.D = problem.D
        self.size = math.prod(problem.shape)
        self.eye = np.eye(self.D)
        indices = np.arange(self.size).reshape(problem.shape)
        self.maps = [problem.flatten(indices, c) for c in problem.cuts]
        self.inverse = [np.argsort(m.ravel()) for m in self.maps]

    def _cut(self, psi, i):
        M = psi[self.maps[i]]
        R = self.D * (M @ M.conj().T) - self.eye
        u = np.vdot(R, R).real / self.D
        g = (4.0 * (R @ M)).ravel()[self.inverse[i]]
        return u, g

    def unpack(self, x):
        z = x.view(np.complex128)
        return (z / np.linalg.norm(z)).reshape(self.problem.shape)

    def value_grad(self, x, tau):
        z = x.view(np.complex128)
        norm = np.linalg.norm(z)
        psi = z / norm
        ids = range(len(self.maps))
        if self.pool is None:
            out = [self._cut(psi, i) for i in ids]
        else:
            out = list(self.pool.map(lambda i: self._cut(psi, i), ids))
        u = np.array([row[0] for row in out])
        logz = logsumexp(u / tau)
        f = tau * (logz - math.log(len(u))) + _ANCHOR * u.mean()
        weights = np.exp(u / tau - logz) + _ANCHOR / len(u)
        g = sum(w * row[1] for w, row in zip(weights, out))
        g = (g - np.vdot(psi, g).real * psi) / norm
        metrics = _metrics(u)
        metrics.update(f=float(f), grad_norm=float(np.linalg.norm(g) * norm))
        return f, g.view(np.float64), metrics


def _metrics(u):
    e = np.sqrt(u)
    return {"max_err": float(e.max()), "mean_err": float(e.mean()),
            "A4est": float(2 * u.sum()), "small_cuts": int(np.count_nonzero(e < 1e-2))}


def _enumerator(problem, psi, u):
    if problem.n % 2 or problem.k != 4:
        return {}
    A = []
    sites = tuple(range(problem.n))
    for w in range(1, problem.k + 1):
        D = problem.d ** w
        total = 2 * u.sum()
        if w < problem.k:
            total = 0.0
            for S in itertools.combinations(sites, w):
                M = psi.transpose(S + tuple(j for j in sites if j not in S)).reshape(D, -1)
                R = D * (M @ M.conj().T) - np.eye(D)
                total += np.vdot(R, R).real / D
        A.append(float(total - sum(math.comb(problem.n-j, w-j) * a for j, a in enumerate(A, 1))))
    return {f"A{j}": a for j, a in enumerate(A, 1)}


def _kick(problem, psi, u, rng, angle, count):
    pairs = list(itertools.combinations(range(problem.n), 2))
    if not pairs:
        return psi, []
    weights = u ** 2
    priorities = np.array([sum(w for w, (S, _) in zip(weights, problem.cuts) if (a in S) != (b in S))
                           for a, b in pairs])
    priorities /= max(priorities.max(), 1e-15)
    p = np.exp(6 * (priorities - 1))
    chosen = rng.choice(len(pairs), min(count, len(pairs)), replace=False, p=p / p.sum())
    d2 = problem.d ** 2
    for i in chosen:
        pair = pairs[i]
        axes = pair + tuple(j for j in range(problem.n) if j not in pair)
        H = rng.normal(size=(d2, d2)) + 1j * rng.normal(size=(d2, d2))
        vals, V = np.linalg.eigh((H + H.conj().T) / 2)
        U = (V * np.exp(1j * angle * vals / np.sqrt(np.mean(vals ** 2)))) @ V.conj().T
        psi = (U @ psi.transpose(axes).reshape(d2, -1)).reshape(problem.shape).transpose(np.argsort(axes))
    return psi, [pairs[i] for i in chosen]


class _Deadline(Exception):
    pass


def _refine(loss, kick, tau, deadline, log, tag, keep):
    x = np.ascontiguousarray(kick, dtype=np.complex128).ravel().view(np.float64)
    accepted = x
    last = None
    accepted_metrics = None
    it = 0
    tlog = 0.0
    reason = "time_limit"

    def fg(z):
        nonlocal last, tlog
        if last is not None and time.perf_counter() >= deadline:
            raise _Deadline
        f, g, last = loss.value_grad(z, tau)
        now = time.perf_counter()
        if now - tlog >= 2.0:
            log({**tag, **last, "phase": "lbfgs_eval", "it": it})
            tlog = now
        return f, g

    def cb(z):
        nonlocal accepted, accepted_metrics, it, reason
        accepted, accepted_metrics = z.copy(), last
        keep(loss.unpack(z), last["max_err"])
        it += 1
        if last["max_err"] < 1e-5:
            reason = "near_solution"
            raise StopIteration
        if last["grad_norm"] < 1e-5:
            reason = "grad_tol"
            raise StopIteration

    f, cached = fg(x)
    accepted_metrics = last
    keep(loss.unpack(x), accepted_metrics["max_err"])
    if accepted_metrics["max_err"] < 1e-5:
        reason = "near_solution"
    else:
        try:
            # Reuse the start evaluation; otherwise scipy evaluates the kick twice.
            first = True

            def objective(z):
                nonlocal first
                if first:
                    first = False
                    return f, cached
                return fg(z)

            result = minimize(objective, x, jac=True, method="L-BFGS-B", callback=cb,
                              options={"maxiter": 500, "maxcor": 12, "gtol": 0.0,
                                       "ftol": 1e-15, "maxls": 20})
            if result.status != 99:
                reason = "optimizer_stop"
        except _Deadline:
            pass
    return loss.unpack(accepted), accepted_metrics, reason, it


def search(problem, rng, budget_s, log):
    saved = [f for f in sorted(_SOURCE.glob("state_n*_d*_s*.npy"))
             if np.load(f, mmap_mode="r").shape == problem.shape]
    large = math.prod(problem.shape) * len(problem.cuts) > 250_000
    field = _prime_power(problem.d)
    cap = 52.0 if saved else (3.4 if field else 8.0)
    end = time.perf_counter() + min(budget_s, cap)
    tau_seq = (0.09, 0.045, 0.15) if saved else (0.3, 0.12, 0.5)
    angle_seq = (0.33, 0.56, 0.74) if saved else (0.34, 0.52, 0.20)
    best, best_err = None, math.inf
    tiers = []

    def keep(psi, mx):
        nonlocal best, best_err
        if mx < best_err:
            best, best_err = psi.copy(), mx

    with threadpool_limits(limits=1), ThreadPoolExecutor(max_workers=4) as pool:
        loss = _Loss(problem, pool if large else None)
        if not saved:
            F = _GF(problem.d) if field else _ModRing(problem.d)
            tiers, _ = _seed_pool(problem, F, rng, time.time() + min(0.42, budget_s * 0.06),
                                  max_codes=900)
        order = rng.permutation(len(saved))
        restart = 0
        while restart < (3 if saved else 12) and (restart == 0 or time.perf_counter() < end):
            source = "structured_code"
            if saved:
                f = saved[order[restart % len(saved)]]
                source, seed = f.name, np.load(f)
            elif tiers:
                tier = int(restart % 4 == 3 and len(tiers) > 1)
                _, rows = tiers[tier]
                C, _ = rows[int(rng.integers(len(rows)))]
                seed = np.zeros(problem.shape, dtype=complex)
                seed[tuple(C.T)] = 1 / math.sqrt(len(C))
            else:
                seed = problem.random_state(rng)
                source = "fallback"
            u = problem.cut_errors(seed) ** 2
            keep(seed, np.sqrt(u.max()))
            tau = tau_seq[restart % len(tau_seq)]
            angle = angle_seq[restart % len(angle_seq)]
            tag = {"restart": restart, "source": source, "tau": tau, "angle": angle}
            if best_err < 1e-9:
                log({**tag, **_metrics(u), "phase": "seed_hit", "grad_norm": 0.0, "converged": True})
                break
            kick, pairs = _kick(problem, seed, u, rng, angle, 1 + restart % 3 if saved else 1)
            if not saved:
                kick += 0.13 * problem.random_state(rng)
                kick /= np.linalg.norm(kick)
            tag["pairs"] = pairs
            log({**tag, **_metrics(u), "phase": "seed"})
            allotted = min(budget_s, cap) / 3 if saved else min(budget_s, cap) * 0.60
            deadline = min(end, time.perf_counter() + allotted)
            psi, m, why, it = _refine(loss, kick, tau, deadline, log, tag, keep)
            u_end = problem.cut_errors(psi) ** 2
            if 1e-12 < m["max_err"] < 1e-5 and time.perf_counter() < end:
                psi = _lm_polish(problem, psi, time.time() + max(0, end-time.perf_counter()),
                                 lambda data: log({**tag, **data, "grad_norm": m["grad_norm"]}), iters=4)
                psi = psi / np.linalg.norm(psi)
                u_end = problem.cut_errors(psi) ** 2
                keep(psi, np.sqrt(u_end.max()))
            log({**tag, **m, **_metrics(u_end), **_enumerator(problem, psi, u_end),
                 "phase": "restart_end", "why": why, "converged": why in ("grad_tol", "near_solution"),
                 "it": it})
            restart += 1
            if best_err < 1e-9:
                break
        ub = problem.cut_errors(best) ** 2
        log({**_metrics(ub), **_enumerator(problem, best, ub), "phase": "done", "restart": restart})
    return best

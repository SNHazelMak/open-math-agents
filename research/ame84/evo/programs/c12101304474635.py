"""Rank-protected smooth minimax continuation on the complex unit sphere."""

import json
import math
import os
import time
from pathlib import Path

import numpy as np
from scipy.linalg.blas import zhemm, zherk
from scipy.linalg.lapack import zpotrf, zpotrs
from scipy.optimize import minimize
from threadpoolctl import threadpool_limits

from engine import core
from strategies.r4s2 import _Graph, _prime_power

NAME = "c12101304474635"
PARENT = "c121012384923fe"
IDEA = "Select the lowest released cut-error graph member as the large-space seed instead of trusting defect score alone."
_RUNS = Path(core.__file__).resolve().parents[1] / "runs"
_CLOCK = time.perf_counter
_EPS = 0.002
_HIT = 3e-10


def _norm(x):
    return math.sqrt(np.vdot(x, x).real)


def _unit(x):
    return x / _norm(x)


def _tangent(x, y):
    return y - x * np.vdot(x, y).real


def _checkpoints(problem):
    """Discover compatible run artifacts from this lineage, not graph literals."""
    # Declared warm start (rule W): the runner exposes AME_INIT as problem.init_from (never set in no-seed mode).
    declared = getattr(problem, "init_from", None)
    if declared:
        return [Path(declared)]
    if any(os.getenv(v) == "1" for v in ("AME_NO_SEED", "AME_NO_FALLBACK")):
        return []
    candidates = {}
    for owner in (PARENT, "exploit_r4"):
        entries = []
        for folder in _RUNS.glob(f"*_{owner}"):
            try:
                rows = json.loads((folder / "summary.json").read_text(encoding="utf-8"))
                for row in rows:
                    n, d = row["n"], row["d"]
                    e = row["final_max_err"]
                    if (n, d, row["status"]) != (problem.n, problem.d, "ok") or e is None:
                        continue
                    path = folder / f"state_n{n}_d{d}_s{row['seed']}.npy"
                    if path.is_file() and np.isfinite(e):
                        entries.append((e, path))
            except (OSError, ValueError, KeyError):
                continue
        candidates[owner] = [p for _, p in sorted(entries)]
    # Alternate parent and sampler basins for successive starts.
    return [
        path for i in range(max(map(len, candidates.values()), default=0))
        for paths in candidates.values() for path in paths[i:i + 1]
    ]


class _Loss:
    def __init__(self, problem):
        self.problem = problem
        self.d = problem.D
        self.shape = problem.shape
        self.cuts = problem.cuts
        self.diag = np.diag_indices(self.d)

    def _cut(self, x, cut):
        m = self.problem.flatten(x.reshape(self.shape), cut)
        c = zherk(self.d, m, lower=1)
        return m, c

    def _cost(self, c):
        c[self.diag] -= 1
        val = (2 * np.vdot(c, c).real - np.sum(c.diagonal().real ** 2)) / self.d
        c[self.diag] += 1
        return max(0.0, val)

    def err2(self, x):
        return np.array([self._cost(self._cut(x, cut)[1]) for cut in self.cuts])

    def value_grad(self, x, tau, mu, pulse):
        grad = np.empty((len(self.cuts), x.size), dtype=complex)
        u = np.empty(len(grad))
        b = np.empty(len(grad))
        scale = 1 + _EPS
        for i, cut in enumerate(self.cuts):
            pulse()
            m, c = self._cut(x, cut)
            u[i] = self._cost(c)
            c[self.diag] -= 1
            g = 4 * zhemm(1, c, m, lower=1)
            c[self.diag] += scale
            chol, info = zpotrf(c, lower=1, overwrite_a=True, clean=False)
            if info:
                raise ArithmeticError(f"Cholesky failed ({info})")
            # Subtract the affine tangent of -log at the identity.
            b[i] = 2 * (0.5 * math.log(scale) - np.log(chol.diagonal().real)).mean()
            inverse_m, info = zpotrs(chol, m, lower=1)
            if info:
                raise ArithmeticError(f"Cholesky solve failed ({info})")
            g += 2 * mu * (m / scale - inverse_m)
            grad[i] = self.problem.unflatten(g, cut).ravel()
        scores = u + mu * b
        peak = float(scores.max())
        weights = np.exp((scores - peak) / tau)
        g = weights @ grad / weights.sum()
        return peak + tau * math.log(weights.mean()), _tangent(x, g), u

    def spectrum(self, x):
        mins, near, zero = [], [], []
        for cut in self.cuts:
            _, c = self._cut(x, cut)
            spec = np.linalg.eigvalsh(c, UPLO="L")
            mins.append(float(spec[0]))
            near.append(int(np.sum(spec < 0.05)))
            tol = np.finfo(float).eps * self.d * max(spec[-1], 1.0)
            zero.append(int(np.sum(spec <= tol)))
        return {"schmidt_min_scaled": min(mins), "near_null_per_cut": near,
                "numerical_rank_deficit_per_cut": zero}

    def linearization(self, x):
        mats = [self.problem.flatten(x.reshape(self.shape), cut) for cut in self.cuts]
        g = np.zeros_like(x)
        u = self.err2(x)
        for cut, m in zip(self.cuts, mats):
            r = self.d * (m @ m.conj().T)
            r[self.diag] -= 1
            g += self.problem.unflatten(2 * (r @ m), cut).ravel()

        def normal(v, pulse):
            out = np.zeros_like(x)
            for cut, m in zip(self.cuts, mats):
                pulse()
                z = self.problem.flatten(v.reshape(self.shape), cut)
                a = z @ m.conj().T
                out += self.problem.unflatten(2 * self.d * ((a + a.conj().T) @ m), cut).ravel()
            return _tangent(x, out)

        return u, _tangent(x, g), normal


class _Trace:
    def __init__(self, log):
        self.log = log
        self.best = None
        self.best_err = math.inf
        self.last = -math.inf
        self.data = None
        self.restart = 0
        self.source = ""

    def keep(self, x, u):
        e = math.sqrt(float(u.max()))
        if e < self.best_err:
            self.best_err, self.best = e, x.copy()

    def record(self, x, u, phase, grad=None, force=False, keep=True, **extras):
        if keep:
            self.keep(x, u)
        e = np.sqrt(u)
        self.data = {"phase": phase, "restart": self.restart, "source": self.source,
                     "max_err": float(e.max()), "min_err": float(e.min()), "mean_err": float(e.mean()),
                     "A4_proxy": float(2 * u.sum()), "best_max_err": self.best_err if self.best is not None else None,
                     "grad_norm": grad, **extras}
        self.pulse(force)

    def pulse(self, force=False):
        now = _CLOCK()
        if self.data is not None and (force or now - self.last >= 4):
            self.log(self.data)
            self.last = now


def _screen(problem, rng, loss, deadline, trace):
    field = _prime_power(problem.d)
    graph = _Graph(problem, "field" if field else "ring", problem.d)
    width, children = 8, 32
    m = len(graph.a)
    population = rng.integers(graph.q, size=(width, children, m), dtype=np.uint8)
    x = graph.state(population[0, 0]).ravel()
    random = _unit(x + 0.31 * problem.random_state(rng).ravel())
    trace.record(random, loss.err2(random), "random_graph", force=True)
    if m == 0:
        return x
    best, best_score = population[0, 0].copy(), math.inf
    generation = 0
    while True:
        defect = graph.defects(population.reshape(-1, m))
        score = (np.count_nonzero(defect, axis=-1) * (1 + defect.shape[1] * graph.size)
                 + defect.sum(axis=-1)).reshape(width, children)
        i, j = np.unravel_index(score.argmin(), score.shape)
        if score[i, j] < best_score:
            best, best_score = population[i, j].copy(), score[i, j]
        trace.pulse()
        if best_score == 0 or _CLOCK() >= deadline:
            # Defect score is only a proxy: among the best released members, use the
            # actual cut objective to pick the seed for continuous optimization.
            pool = population.reshape(-1, m)
            pool_score = score.ravel()
            order = np.argsort(pool_score, kind="stable")[:min(16, len(pool))]
            chosen = graph.state(best).ravel()
            chosen_err = float(loss.err2(chosen).max())
            for idx in order:
                cand = graph.state(pool[idx]).ravel()
                err = float(loss.err2(cand).max())
                if err < chosen_err:
                    chosen, chosen_err = cand, err
            return chosen
        winners = (score + rng.random(score.shape)).argmin(axis=1)
        population = np.repeat(population[np.arange(width), winners, None], children, axis=1)
        for k in range(3):
            a, b = np.indices((width, (children - 1) // (k + 1)))
            b += 1 if k == 0 else children - b.shape[1]
            j = rng.integers(m, size=b.shape)
            delta = rng.integers(1, graph.q, size=b.shape)
            population[a, b, j] = (population[a, b, j].astype(int) + delta) % graph.q
        generation += 1
        if generation % 9 == 0:
            population[generation // 9 % width] = rng.integers(
                graph.q, size=(children, m), dtype=np.uint8)


def _start(problem, rng, loss, trace, checkpoints, ordinal, deadline):
    trace.source = "generated"
    x = _screen(problem, rng, loss, deadline, trace)
    noise = problem.random_state(rng).ravel()
    x = _unit(x + 0.19 * noise)
    u = loss.err2(x)
    if checkpoints:
        for offset in range(len(checkpoints)):
            p = checkpoints[(ordinal + offset) % len(checkpoints)]
            try:
                cand = np.load(p, allow_pickle=False)
                if cand.shape != problem.shape or not np.all(np.isfinite(cand)) or not _norm(cand):
                    continue
            except (OSError, ValueError):
                continue
            cand = _unit(cand.ravel().astype(complex))
            if loss.err2(cand).max() < 0.01:
                cand = _unit(cand + 0.19 * noise)
            uc = loss.err2(cand)
            if uc.max() >= u.max():
                continue
            spec = loss.spectrum(cand)
            if (spec["schmidt_min_scaled"] > 0.001
                    and 3 * sum(v > 0 for v in spec["near_null_per_cut"]) <= len(loss.cuts)):
                x, u = cand, uc
                trace.source = p.parent.name + "/" + p.name
                break
    j = 0
    while u.max() < 0.01 and x.size > 1 and loss.d > 1:
        j += 1
        x = _unit(x + min(0.5, 0.08 * j) * problem.random_state(rng).ravel())
        u = loss.err2(x)
    trace.record(x, u, "start", force=True, **loss.spectrum(x))
    return x, u


class _StageEnd(Exception):
    pass


def _minimax(loss, x, trace, deadline, tau, mu):
    state = (x, loss.err2(x))
    count = 0
    why = "stationary"

    def f(y):
        nonlocal state, count, why
        if _CLOCK() >= deadline:
            why = "clock"
            raise _StageEnd
        y = y.view(np.complex128)
        norm = _norm(y)
        trial = y / norm
        val, g, u = loss.value_grad(trial, tau, mu, trace.pulse)
        trace.keep(trial, u)
        count += 1
        # The last callback point is preferred over rejected line-search trials.
        last[0] = (trial, u, _norm(g))
        if u.max() < 0.04 ** 2:
            why = "LM"
            state = (trial, u)
            raise _StageEnd
        return val, (g / norm).view(np.float64)

    def callback(_):
        nonlocal state
        v, u, g = last[0]
        state = (v, u)
        trace.record(v, u, "minimax", g, tau=tau, mu=mu, evaluations=count)
        if g < 1e-7 * math.sqrt(float(u.max())):
            raise _StageEnd

    last = [(*state, None)]
    try:
        minimize(f, x.copy().view(np.float64), jac=True, method="L-BFGS-B", callback=callback,
                 options={"ftol": 0.0, "gtol": 0.0, "maxiter": 10**8, "maxfun": 10**8,
                          "maxcor": 12, "maxls": 24})
    except _StageEnd:
        pass
    x, u = state
    trace.record(x, u, "stage_end", last[0][2], force=why != "stationary",
                 why=why, tau=tau, mu=mu, evaluations=count)
    return x, u, why


def _lm(loss, x, u, trace, deadline):
    lam = 1e-4
    while _CLOCK() < deadline and u.max() > _HIT**2:
        u, g, normal = loss.linearization(x)
        rhs = -g
        r, p = rhs.copy(), rhs.copy()
        s = np.zeros_like(x)
        rr = rr0 = np.vdot(r, r).real
        while rr > rr0 * 1e-8 and _CLOCK() < deadline:
            ap = normal(p, trace.pulse) + lam * p
            curvature = np.vdot(p, ap).real
            if curvature <= 0:
                break
            alpha = rr / curvature
            s += alpha * p
            r -= alpha * ap
            rn = np.vdot(r, r).real
            p = r + (rn / rr) * p
            rr = rn
        cand = _unit(x + s)
        uc = loss.err2(cand)
        trace.keep(cand, uc)
        if uc.sum() < u.sum():
            x, u = cand, uc
            lam = max(lam * 0.2, 1e-14)
        else:
            lam *= 5
        trace.record(x, u, "LM", math.sqrt(rr0), damping=lam)
        if lam > 1e5:
            break
    return x, u


def search(problem, rng, budget_s, log):
    began = _CLOCK()
    end = began + budget_s
    trace = _Trace(log)
    with threadpool_limits(limits=1, user_api="blas"):
        loss = _Loss(problem)
        checkpoints = _checkpoints(problem)
        try:
            ordinal = int(rng.bit_generator.seed_seq.entropy)
        except (AttributeError, TypeError, ValueError):
            ordinal = int(rng.integers(2**31))
        restarts = max(1, int(budget_s // 1200))
        for restart in range(restarts):
            started = _CLOCK()
            trace.restart = restart
            stop = began + (restart + 1) * budget_s / restarts
            x, u = _start(problem, rng, loss, trace, checkpoints, ordinal + restart,
                          started + 0.08 * max(0, stop - started))
            if x.size == 1 or loss.d == 1:
                return trace.best.reshape(problem.shape)
            baseline = float(u.max())
            mu0 = 0.075 if (ordinal + restart) % 2 == 0 else 0.12
            schedule = ((0.08, 0.20, 1.0), (0.025, 0.47, 0.65), (0.008, 0.75, 0.5),
                        (0.0025, 1.0, 0.35))
            step = 0
            while _CLOCK() < stop and trace.best_err > _HIT:
                if u.max() < 0.04 ** 2:
                    x, u = _lm(loss, x, u, trace, stop)
                    if trace.best_err <= _HIT or _CLOCK() >= stop:
                        break
                sharp = 1.0
                if step < len(schedule):
                    tau_rel, fraction, mu_rel = schedule[step]
                    stage_end = started + fraction * (stop - started)
                    if _CLOCK() >= stage_end:
                        step += 1
                        continue
                else:
                    extra = step - len(schedule)
                    tau_rel = max(2e-5, schedule[-1][0] * 0.6 ** min(extra + 1, 20))
                    mu_rel = max(0.05, schedule[-1][2] * 0.85 ** min(extra + 1, 20))
                    stage_end = stop
                    if extra > 0 and extra % 4 == 0:
                        # Plateau escape: kick orthogonally to the smooth-max gradient so the
                        # perturbation slides along the level set instead of raising the peak.
                        base = trace.best
                        _, g, _ = loss.value_grad(base, tau_rel * baseline, mu0 * mu_rel, trace.pulse)
                        kick = _tangent(base, problem.random_state(rng).ravel())
                        if _norm(g) > 0:
                            gh = g / _norm(g)
                            kick = kick - gh * np.vdot(gh, kick)
                        if _norm(kick) > 0:
                            kick = kick / _norm(kick)
                        x = _unit(base + (0.003 + 0.002 * (extra % 5)) * kick)
                        u = loss.err2(x)
                        # Every other kick runs a sharper active-set smooth-max focused on the worst cuts.
                        if (extra // 4) % 2 == 1:
                            sharp = 0.1
                tau = max(1e-14, sharp * tau_rel * min(baseline, float(u.max())))
                stage_x, stage_u, why = _minimax(loss, x, trace, stage_end, tau, mu0 * mu_rel)
                x, u = stage_x, stage_u
                if why != "LM":
                    step += 1
            trace.record(x, u, "restart_end", force=True, elapsed=_CLOCK() - started,
                         time_limited=_CLOCK() >= stop)
            if trace.best_err <= _HIT:
                break
        x = trace.best
        u = loss.err2(x)
        trace.record(x, u, "best", force=True, budget=budget_s, elapsed=_CLOCK() - began,
                     **loss.spectrum(x))
        return x.reshape(problem.shape)

# replicate 0 of seed-deform


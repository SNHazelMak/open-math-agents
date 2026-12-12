"""Exact graph cut screening followed by annealed sphere trust steps."""

import json
import math
import os
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
from scipy.linalg.blas import zhemm, zherk
from threadpoolctl import threadpool_limits

from strategies.r1s3 import _GF, _prime_power
from strategies.r3s2 import _enumerator, _kick

NAME = "23ae3cb2-c263-41c7-b857-4d33466aa7db"
PARENT = "8fde7cb1-5dbd-4532-9026-a83394b69df5"
IDEA = "Migrant seeding in the seed race: the second graph starter's slot restarts from the first slot's best state with a gentle 0.05-angle kick instead of its own graph state, so the race refines a shared basin."

_RUNS = Path(__file__).resolve().parents[1] / "runs"


def _prime_factors(q):
    factors = []
    for p in range(2, q + 1):
        if q % p == 0:
            factors.append(p)
            while q % p == 0:
                q //= p
        if q == 1:
            break
    return factors


def _rank_binary(a):
    if a.shape[-1] <= 8:
        rows = np.packbits(a, axis=-1, bitorder="little")[..., 0]
    else:
        rows = (a.astype(np.uint64) << np.arange(a.shape[-1], dtype=np.uint64)).sum(axis=-1)
    shape = rows.shape[:-1]
    rank = np.zeros(shape, dtype=np.int16)
    for bit in range(a.shape[-1]):
        selected = ((rows >> bit) & 1).astype(bool)
        p = selected.argmax(axis=-1)[..., None]
        pivot = np.take_along_axis(rows, p, axis=-1)
        rank += selected.any(axis=-1)
        rows ^= np.where(selected, pivot, rows.dtype.type(0))
    return rank


def _rank_field(a, F):
    mul, add = np.asarray(F.mul_t), np.asarray(F.add_t)
    neg, inv = np.asarray(F.neg), np.array([0] + F.inv[1:])
    rank = np.zeros(a.shape[:-2], dtype=np.int16)
    for c in range(a.shape[-1]):
        col = a[..., c]
        p = (col != 0).argmax(axis=-1)
        pivot = np.take_along_axis(a, p[..., None, None], axis=-2)
        rank += (pivot[..., 0, c] != 0)
        vec = mul[inv[pivot[..., c, None]], pivot]
        a = add[a, mul[neg[col[..., None]], vec]]
    return rank


class _Graph:
    def __init__(self, problem, kind, q, h=1):
        self.problem, self.kind, self.q, self.h = problem, kind, q, h
        self.size = problem.n * h
        a, b = np.triu_indices(self.size, 1)
        cross = a // h != b // h
        self.a, self.b = a[cross], b[cross]
        self.sl, self.sr = [
            np.array([[h * j + b for j in cut[i] for b in range(h)] for cut in problem.cuts])
            for i in (0, 1)
        ]
        self.fields = [_GF(p) for p in _prime_factors(q)] if kind == "ring" else [_GF(q)]

    def adjacency(self, edges):
        g = np.zeros((len(edges), self.size, self.size), dtype=np.uint8)
        g[:, self.a, self.b] = g[:, self.b, self.a] = edges
        return g

    def defects(self, edges):
        B = self.adjacency(edges)[:, self.sl[:, :, None], self.sr[:, None, :]]
        ranks = []
        for F in self.fields:
            A = B % F.q if self.kind == "ring" else B
            if F.q == 2 and A.shape[-1] <= 64:
                r = _rank_binary(A)
            else:
                r = _rank_field(A, F)
            ranks.append(self.sl.shape[-1] - r)
        return sum(ranks)

    def state(self, edges):
        x = np.array(np.unravel_index(np.arange(self.q**self.size), (self.q,) * self.size))
        phase = np.zeros(x.shape[1], dtype=np.int32)
        if self.kind == "ring":
            for a, b, w in zip(self.a, self.b, edges):
                if w:
                    phase = (phase + int(w) * x[a] * x[b]) % self.q
            roots = np.exp(2j * np.pi * np.arange(self.q) / self.q)
        else:
            F = self.fields[0]
            mul, add = np.asarray(F.mul_t), np.asarray(F.add_t)
            for a, b, w in zip(self.a, self.b, edges):
                if w:
                    phase = add[phase, mul[mul[w, x[a]], x[b]]]
            tr = np.zeros(self.q, dtype=int)
            xp = np.arange(self.q)
            for _ in range(F.k):
                tr = add[tr, xp]
                prev = xp
                for _ in range(F.p - 1):
                    xp = mul[xp, prev]
            phase = tr[phase]
            roots = np.exp(2j * np.pi * np.arange(F.p) / F.p)
            if F.p == 2:
                roots = np.array([1.0, -1.0], dtype=complex)
        return (roots[phase] / math.sqrt(len(phase))).reshape(self.problem.shape)


def _search_graph(graph, rng, deadline, log):
    width, children = 5, 40
    m = len(graph.a)
    # A wheel and a cycle complement random starting populations.
    edges = rng.integers(graph.q, size=(width * children, m), dtype=np.uint8)
    a, b = graph.a, graph.b
    if graph.size >= 3:
        edges[0] = (a == 0) | (b == a + 1) | ((a == 1) & (b == graph.size - 1))
        edges[1] = (b == a + 1) | ((a == 0) & (b == graph.size - 1))
    best = None
    tlog = time.perf_counter()
    for it in range(100_000):
        defects = graph.defects(edges)
        bad = np.count_nonzero(defects, axis=1)
        score = bad * (1 + defects.shape[1] * graph.sl.shape[1] * len(graph.fields)) + defects.sum(axis=1)
        i = score.argmin()
        if best is None or score[i] < best[0]:
            best = (int(score[i]), edges[i].copy(), defects[i].copy())
        now = time.perf_counter()
        if now - tlog >= 1.8 or best[0] == 0 or now >= deadline:
            _, _, best_defects = best
            progress = {"phase": "graph_pool", "restart": 0, "kind": graph.kind,
                        "perfect_cuts": len(best_defects) - int(np.count_nonzero(best_defects)),
                        "grad_norm": None, "generation": it}
            if graph.kind != "ring":
                progress["max_err"] = math.sqrt(graph.q ** int(best_defects.max()) - 1)
            log(progress)
            tlog = now
        if best[0] == 0 or now >= deadline or not m:
            return best, it + 1
        # Island-style elitism with neutral moves and periodic uncorrelated proposals.
        island = score.reshape(width, children)
        tie = rng.random(island.shape) * 0.49
        ids = np.arange(width) * children + (island + tie).argmin(axis=1)
        parents = edges[ids]
        edges = np.repeat(parents, children, axis=0)
        rows = np.arange(len(edges)).reshape(width, children)[:, 1:].ravel()
        for passes, picked in enumerate(np.array_split(rows, [int(.73 * len(rows)), int(.92 * len(rows))]), 1):
            for _ in range(passes):
                j = rng.integers(m, size=len(picked))
                delta = rng.integers(1, graph.q, size=len(picked), dtype=np.uint8)
                edges[picked, j] = (edges[picked, j].astype(int) + delta) % graph.q
        if it % 11 == 10:
            w = island.min(axis=1).argmax()
            edges[w * children:(w + 1) * children] = rng.integers(
                graph.q, size=(children, m), dtype=np.uint8)


def _archive(problem):
    if os.getenv("AME_NO_FALLBACK") == "1":
        return []
    rows = []
    for folder in sorted(_RUNS.glob("*_r3s2*")):
        summary = folder / "summary.json"
        if not summary.is_file():
            continue
        for rec in json.loads(summary.read_text(encoding="utf-8")):
            if (rec["n"], rec["d"]) == (problem.n, problem.d) and rec["status"] == "ok":
                name = f"state_n{rec['n']}_d{rec['d']}_s{rec['seed']}.npy"
                rows.append((rec["final_max_err"], folder / name))
    seeds = []
    for _, p in sorted(rows)[:1]:
        if p.is_file():
            z = np.load(p, allow_pickle=False)
            if z.shape == problem.shape:
                seeds.append((f"archive:{p.parent.name}/{p.name}", z, {}))
    return seeds


def _metrics(u):
    return {"max_err": float(np.sqrt(u.max())), "mean_err": float(np.sqrt(u).mean()),
            "A4_proxy": float(2 * u.sum()), "perfect_cuts": int(np.count_nonzero(u < 1e-18))}


class _Loss:
    def __init__(self, problem, workers):
        self.D = problem.D
        self.workers = workers
        idx = np.arange(math.prod(problem.shape)).reshape(problem.shape)
        self.maps = [np.asfortranarray(problem.flatten(idx, c)) for c in problem.cuts]
        self.inv = [np.argsort(m.ravel()) for m in self.maps]
        self.diag = np.diag_indices(self.D)

    def cut(self, args):
        psi, i = args
        M = psi[self.maps[i]]
        R = zherk(self.D, M, lower=1)
        R[self.diag] -= 1.0
        d = R[self.diag].real
        u = max((2 * np.vdot(R, R).real - np.dot(d, d)) / self.D, 0.0)
        g = zhemm(4.0, R, M, lower=1)
        return u, g.ravel()[self.inv[i]]

    def grad(self, psi, tau):
        jobs = [(psi, i) for i in range(len(self.maps))]
        rows = (list(self.workers.map(self.cut, jobs)) if psi.size * len(jobs) >= 200_000
                else list(map(self.cut, jobs)))
        u = np.array([r[0] for r in rows])
        top = u.max()
        w = np.exp((u - top) / tau)
        f = top + tau * np.log(w.mean())
        w /= w.sum()
        g = np.zeros_like(psi)
        for weight, (_, part) in zip(w, rows):
            g += weight * part
        return float(f), _tangent(psi, g), u


def _tangent(x, y):
    return y - x * np.vdot(x, y)


def _dot(x, y):
    return np.vdot(x, y).real


def _direction(g, memory):
    q, alpha = g.copy(), []
    for s, y, rho in reversed(memory):
        a = rho * _dot(s, q)
        alpha.append(a)
        q -= a * y
    if memory:
        _, y, rho = memory[-1]
        q *= np.clip(1 / (rho * _dot(y, y)), 1e-3, 20.0)
    for (s, y, rho), a in zip(memory, reversed(alpha)):
        q += s * (a - rho * _dot(y, q))
    return -q


def _refine(loss, x, tau, deadline, report, keep, stage):
    memory, radius, count, rejected = [], 0.18, 0, 0
    f, g, u = loss.grad(x, tau)
    keep(x, u)
    gnorm = np.linalg.norm(g)
    reason, tlog = "time_limit", -math.inf
    while True:
        now = time.perf_counter()
        if now - tlog >= 1.7:
            report({**_metrics(u), "phase": "descent", "tau": tau, "stage": stage,
                    "grad_norm": float(gnorm), "it": count, "radius": radius, "loss": f,
                    "rejected": rejected})
            tlog = now
        if u.max() < 1e-18:
            reason = "hit"
            break
        if gnorm < 1e-5 and u.max() > 1e-12:
            reason = "grad_tol"
            break
        if now >= deadline:
            break
        p = _tangent(x, _direction(g, memory))
        dp = _dot(p, g)
        if dp >= 0:
            memory.clear()
            p, dp = -g, -gnorm**2
        fac = min(1.0, radius / np.linalg.norm(p))
        step = fac * p
        x1 = x + step
        x1 /= np.linalg.norm(x1)
        f1, g1, u1 = loss.grad(x1, tau)
        predicted = (-dp * fac) * (1 - .5 * fac)
        agreement = (f - f1) / predicted
        if agreement < .25:
            radius *= .35
        elif agreement > .75 and fac < .99:
            radius = min(radius * 2, .7)
        if agreement >= .08:
            # Horizontally transport history along the retraction's great circle.
            v = (x + x1) / (1 + _dot(x1, x))

            def transport(h):
                return h - np.vdot(x1, h) * v

            memory = [(transport(s), transport(y), rho) for s, y, rho in memory]
            s = transport(step)
            y = g1 - transport(g)
            sy = _dot(s, y)
            if sy > 1e-9 * np.linalg.norm(s) * np.linalg.norm(y):
                memory = (memory + [(s, y, 1 / sy)])[-7:]
            x, f, g, u, gnorm = x1, f1, g1, u1, np.linalg.norm(g1)
            keep(x, u)
            count += 1
        else:
            rejected += 1
            if radius < 1e-10:
                reason = "trust_stall"
                break
    report({**_metrics(u), "phase": "stage_end", "tau": tau, "stage": stage,
            "grad_norm": float(gnorm), "it": count, "radius": radius, "why": reason,
            "loss": f, "rejected": rejected})
    return x, u, float(gnorm), reason, count


def search(problem, rng, budget_s, log):
    t0 = time.perf_counter()
    cap = min(.37 * budget_s, (budget_s / 20)**5)
    end = t0 + cap
    d = problem.d
    pp = _prime_power(d)
    graphs = [(_Graph(problem, "field", d), 1.0)] if pp else []
    if pp and pp[1] > 1:
        graphs.append((_Graph(problem, "grouped_prime", pp[0], pp[1]), 5.5))
    if not pp or pp[1] > 1:
        graphs.append((_Graph(problem, "ring", d), 1.0))
    graph_time = min(7.0, .18 * cap)
    offset = 0.0
    candidates = []
    best, best_u = None, None

    def keep(z, u):
        nonlocal best, best_u
        if best_u is None or u.max() < best_u.max():
            best, best_u = z.copy(), u.copy()

    with threadpool_limits(limits=1), ThreadPoolExecutor(max_workers=4) as workers:
        weights = sum(w for _, w in graphs)
        for graph, w in graphs:
            offset += w / weights
            (score, edges, defects), trials = _search_graph(
                graph, rng, t0 + offset * graph_time, log)
            z = graph.state(edges)
            u = problem.cut_errors(z)**2
            m = _metrics(u)
            if m["perfect_cuts"] != len(defects) - np.count_nonzero(defects):
                raise ValueError("graph rank prediction disagrees with numerical cuts")
            desc = {"kind": graph.kind, "graph_edges": edges.tolist(), "generations": trials,
                    "rank_deficits": defects.tolist()}
            log({**desc, **m, "phase": "graph_end", "restart": 0, "grad_norm": None})
            candidates.append((graph.kind, z, desc, u))
            if score == 0:
                break
        ranked = sorted(candidates, key=lambda row: (-np.count_nonzero(row[3] >= 1e-18),
                                                    -row[3].sum()))
        graph_seed = ranked[0]
        starters = [row[:3] for row in ranked[:2]]
        if graph_seed[3].max() < 1e-18:
            keep(graph_seed[1], graph_seed[3])
        loss = _Loss(problem, workers)
        middle = time.perf_counter() + .27 * max(end - time.perf_counter(), 0)
        tag = {"restart": 0, "source": None}

        def report(m):
            log({**tag, **m})

        # Race the two best graph starters for equal slices of the middle window; only the winner continues.
        starts = []
        for source, z, _ in starters:
            u = problem.cut_errors(z)**2
            keep(z, u)
            z = np.asarray(z, dtype=complex)
            z /= np.linalg.norm(z)
            concentration = max(0.0, 1 - u.mean() / max(u.max(), 1e-18))
            angle = .002 + .61 * concentration**6
            if u.max() < 1e-18:
                angle = .002
            x, pairs = _kick(problem, z, u, rng, angle, 2)
            x = np.ascontiguousarray(x, dtype=np.complex128).ravel()
            x /= np.linalg.norm(x)
            starts.append((source, x, u, angle, pairs))
        race = []
        for i, (source, x, u, angle, pairs) in enumerate(starts):
            tag["source"] = source
            if race and race[0][0] >= 1e-18:
                # Migrant seeding: the later starter restarts from the first slot's best state, kicked gently.
                lead = min(race, key=lambda row: row[0])
                mz = lead[1].reshape(problem.shape)
                mz = mz / np.linalg.norm(mz)
                x, pairs = _kick(problem, mz, lead[2], rng, .05, 2)
                x = np.ascontiguousarray(x, dtype=np.complex128).ravel()
                x /= np.linalg.norm(x)
                angle = .05
                source = f"migrant:{lead[3]}"
                tag["source"] = source
            report({**_metrics(u), "phase": "seed", "grad_norm": None, "angle": angle,
                    "pairs": pairs})
            slot_end = time.perf_counter() + (middle - time.perf_counter()) / (len(starts) - i)
            xr, ur, _, reason, count = _refine(loss, x, .085, slot_end, report, keep, 0)
            race.append((float(ur.max()), xr, ur, source, reason, count))
        _, x, u, source, reason, steps = min(race, key=lambda row: row[0])
        tag["source"] = source
        gnorm = None
        for stage, (tau, deadline) in enumerate(((.085, middle), (.028, end))):
            if reason == "hit":
                break
            x, u, gnorm, reason, count = _refine(loss, x, tau, deadline, report, keep, stage)
            steps += count
        report({**_metrics(u), **_enumerator(problem, x.reshape(problem.shape), u),
                "phase": "restart_end", "why": reason, "grad_norm": gnorm, "it": steps,
                "converged": reason in {"hit", "grad_tol"}, "tau": tau})
        report({**_metrics(best_u), **_enumerator(problem, best.reshape(problem.shape), best_u),
                "phase": "done", "grad_norm": None})
    return best.reshape(problem.shape)

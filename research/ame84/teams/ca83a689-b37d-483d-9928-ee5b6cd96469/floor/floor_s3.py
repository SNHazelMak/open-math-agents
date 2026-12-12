import argparse
import hashlib
import time

import floor_test as ft
from floor_s2 import kick as tangent_kick, pin_path, polish
import numpy as np


class Trace(ft.Trace):
    def __init__(self, tag, smoke):
        super().__init__(tag, save=True)
        if smoke:
            self.file = ft.HERE / f"{tag}.npy"
        self.best_x = self.high_x = None

    def reset(self, cell):
        self.cell, self.best, self.best_x = cell, np.inf, None

    def consider(self, x, source, a3=None):
        old_best, old_high = self.best, self.high
        score = super().consider(x, source, a3)
        if self.best < old_best:
            self.best_x = ft.unit(x)
        if self.high < old_high:
            self.high_x = ft.unit(x)
        return score


def load_seed(path):
    raw = np.load(path, allow_pickle=False)
    norm = ft.norm(raw)
    if raw.shape != ft.P.shape or not np.isfinite(norm) or norm == 0:
        raise ValueError(f"invalid seed: {path}")
    x = ft.unit(raw)
    return x, ft.score(x), hashlib.sha256(path.read_bytes()).hexdigest()


def pair_kick(x, space, radius, rng):
    y, pairs = x, []
    for _ in range(3):
        pair = tuple(sorted(int(i) for i in rng.choice(8, 2, replace=False)))
        cut = ft.spec(pair)
        y = ft.unflat(ft.random_unitary(rng, 16, 0.42) @ ft.flat(y, cut), cut)
        pairs.append(pair)
    v = space.project(y)
    v = v - x * np.vdot(x, v)
    if ft.norm(v) < 1e-12:
        raise RuntimeError("empty projected pair kick")
    return space.retract(np.sqrt(1 - radius**2) * x + radius * ft.unit(v)), pairs


def anneal(x, space, trace, start, budget, stages, label):
    for i, (frac, tau) in enumerate(stages):
        x = ft.optimize(x, space, start + frac * budget, trace, tau, 0, None, f"{label}_{i}")
    return ft.bundle(x, space, start + budget, trace)


def escape(x, space, trace, start, budget):
    for j, (method, radius) in enumerate((("noise", 0.08), ("pair", 0.18))):
        rng = np.random.default_rng(611420 + j)
        y, pairs = (tangent_kick(x, space, method, radius, rng) if method == "noise"
                    else pair_kick(x, space, radius, rng))
        trace.log("kick", trial=j, method=method, radius=radius, pairs=pairs,
                  overlap_sq=float(abs(np.vdot(x, y))**2), score=trace.consider(y, "kick"))
        y = anneal(y, space, trace, start + j * budget / 2, budget / 2,
                   ((0.32, 3e-2), (0.56, 3e-3), (0.75, 3e-4), (0.89, 3e-6)), f"escape_{j}")
        score = trace.consider(y, "escape_endpoint")
        trace.log("kick_end", trial=j, score=score, overlap_sq=float(abs(np.vdot(x, y))**2),
                  A3=ft.weights3(y))
    return trace.best_x


def primary(seed, space, arm, seconds, trace, smoke):
    trace.reset(f"evo_{space.name}_{arm}")
    pin = arm == "pin"
    a3 = ft.weights3(seed)
    baseline = trace.consider(seed, "cell_start", a3 if pin else None)
    trace.log("cell_start", score=baseline, A3=a3, budget=seconds, order=space.order)
    start = time.monotonic()
    if arm == "escape":
        x = escape(seed, space, trace, start, seconds)
    elif pin:
        x = pin_path(seed, space, start, seconds, trace)
    else:
        x = polish(seed, space, start, seconds, trace, arm)
    spent = round(time.monotonic() - start, 3)
    a3 = ft.weights3(x)
    score = trace.consider(x, "endpoint", a3 if pin else None)
    if not smoke:
        ft.diagnose(x, space, trace, pin=pin)
    best = trace.best if np.isfinite(trace.best) else None
    trace.log("cell_end", score=score, best=best, delta=None if best is None else best - baseline,
              optimizer_seconds=spent, overlap_sq=float(abs(np.vdot(seed, x))**2), A3=a3,
              residual=space.residual(x), pin_feasible=max(a3) <= ft.PIN_TOL if pin else None)
    return best


def chain(seed, space, trace, args, source):
    trace.reset("chain_polish")
    baseline = trace.consider(seed, "chain_start")
    trace.log("chain_start", score=baseline, source=source, A3=ft.weights3(seed))
    x = anneal(seed, space, trace, time.monotonic(), args.polish_seconds,
               ((0.47, 1e-4), (0.88, 3e-5)), "polish")
    trace.consider(x, "polish_endpoint")
    x = trace.best_x
    trace.log("polish_end", score=trace.best, A3=ft.weights3(x))
    menu = (("noise", 0.05), ("pair", 0.08), ("noise", 0.08),
            ("pair", 0.12), ("noise", 0.12), ("pair", 0.05))
    j = 0
    while True:
        start = time.monotonic()
        slot = min(args.hop_seconds, args.job_seconds - (start - trace.start))
        if slot < min(120, args.hop_seconds) or (args.smoke and j == 2):
            break
        method, radius = menu[j % len(menu)]
        rng = np.random.default_rng(863720 + j)
        trace.reset(f"chain_hop_{j}")
        before = trace.consider(x, "hop_anchor")
        y, pairs = (tangent_kick(x, space, method, radius, rng) if method == "noise"
                    else pair_kick(x, space, radius, rng))
        trace.log("hop", method=method, radius=radius, pairs=pairs, budget=slot, anchor_score=before,
                  score=trace.consider(y, "hop_kick"), overlap_sq=float(abs(np.vdot(x, y))**2))
        y = anneal(y, space, trace, start, slot, ((0.33, 3e-3), (0.62, 3e-4), (0.83, 3e-5)), "hop")
        end = trace.consider(y, "hop_endpoint")
        x_next = trace.best_x
        trace.log("hop_end", endpoint=end, best=trace.best, delta=trace.best - before,
                  overlap_sq=float(abs(np.vdot(x, x_next))**2))
        x = x_next
        j += 1
    trace.reset("chain_summary")
    score = trace.consider(x, "chain_endpoint")
    trace.log("chain_end", source=source, baseline=baseline, best=score, delta=score - baseline, hops=j,
              A3=ft.weights3(x))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cell-seconds", type=float, default=130)
    parser.add_argument("--fit-seconds", type=float, default=65)
    parser.add_argument("--polish-seconds", type=float, default=440)
    parser.add_argument("--hop-seconds", type=float, default=205)
    parser.add_argument("--job-seconds", type=float, default=2610)
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    seconds = (args.cell_seconds, args.fit_seconds, args.polish_seconds, args.hop_seconds, args.job_seconds)
    if not all(np.isfinite(t) and t > 0 for t in seconds) or args.job_seconds > 2610:
        parser.error("budgets must be positive and finite, with a job ceiling of 2610 s")
    if args.smoke:
        args.cell_seconds = min(args.cell_seconds, 4)
        args.fit_seconds = min(args.fit_seconds, 10)
        args.polish_seconds = min(args.polish_seconds, 5)
        args.hop_seconds = min(args.hop_seconds, 5)
        args.job_seconds = min(args.job_seconds, 75)
    if 8 * args.cell_seconds + args.fit_seconds + args.polish_seconds >= args.job_seconds:
        parser.error("total budget must leave time for the hop phase")
    trace = Trace("s3_smoke" if args.smoke else "session3", args.smoke)
    try:
        full = ft.Space("full")
        evo = load_seed(ft.ROOT / "evo" / "best_state.npy")
        shared_path = ft.HERE.parent / "shared_best.npy"
        shared = load_seed(shared_path) if shared_path.is_file() else None
        seeds = [("evo", evo)] + ([("shared", shared)] if shared is not None else [])
        for name, (x, _, digest) in sorted(seeds, key=lambda item: item[1][1]):
            trace.log("seed", name=name, score=trace.consider(x, name), sha256=digest, A3=ft.weights3(x))
        x, baseline, _ = evo
        trace.reset("evo_witness")
        trace.baseline = baseline
        ft.start_witness(x, trace)
        witness = trace.best
        spaces = [(full, x)]
        try:
            twisted, y = ft.fit_twist(x, trace.log, args.fit_seconds)
        except RuntimeError as exc:
            trace.log("symmetry_unavailable", reason=str(exc))
        else:
            spaces.append((twisted, y))
            trace.log("symmetry_start", score=ft.score(y), order=twisted.order,
                      residual=twisted.residual(y), gauge="local-unitary")
        results = {}
        for arm in ("escape", "plain", "barrier", "pin"):
            for space, seed in spaces:
                results[f"{space.name}_{arm}"] = primary(seed, space, arm, args.cell_seconds, trace, args.smoke)
        trace.reset("evo_summary")
        best = min(v for v in (baseline, witness, *results.values()) if v is not None)
        trace.log("primary_end", baseline=baseline, best=best, delta=best - baseline,
                  material_drop=baseline - best >= 1e-4, all_cells=len(results) == 8, cells=results)
        if shared is not None:
            chain(shared[0], full, trace, args, "shared")
        else:
            chain(trace.high_x, full, trace, args, "evo_derived_best")
        trace.reset("job_summary")
        trace.log("job_end", best=trace.high)
    except Exception as exc:
        trace.log("job_error", kind=type(exc).__name__, message=str(exc))
        raise SystemExit(1) from None


if __name__ == "__main__":
    main()

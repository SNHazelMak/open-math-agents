import argparse
import hashlib
import time

import floor_test as ft
import numpy as np


def seed_from(path, name, trace):
    raw = np.load(path, allow_pickle=False)
    if raw.shape != ft.P.shape or not np.all(np.isfinite(raw)) or not ft.norm(raw):
        raise ValueError(f"invalid {name} seed")
    x = ft.unit(raw)
    s = trace.consider(x, name)
    trace.log("seed", name=name, score=s, A3=ft.weights3(x),
              sha256=hashlib.sha256(path.read_bytes()).hexdigest())
    return x, s


def polish(x, space, t0, budget, trace, arm):
    mu = 0.02625 if arm == "barrier" else 0
    for i, (frac, tau, weight) in enumerate(((0.17, 3e-4, 1), (0.34, 3e-5, 0.5),
                                             (0.52, 3e-6, 0.125), (0.68, 3e-7, 0))):
        x = ft.optimize(x, space, t0 + frac * budget, trace, tau, mu * weight, None, i)
    return ft.bundle(x, space, t0 + budget, trace)


def pin_path(x, space, t0, budget, trace):
    first = None
    phases = (((0.11, 3e-4), (0.25, 3e-5), (0.41, 3e-6), (0.58, 3e-7)),
              ((0.75, 3e-5), (0.86, 3e-6)))
    for j, stages in enumerate(phases):
        pins = ft.Pins()
        if j:
            pins.rho = 32.0
        for i, (frac, tau) in enumerate(stages):
            x = ft.optimize(x, space, t0 + frac * budget, trace, tau, 0, pins, f"pin_{j}_{i}")
            pins.update(x)
        x = ft.pin_polish(x, space, t0 + (0.68 if j == 0 else 1.0) * budget, trace)
        a3 = ft.weights3(x)
        s = trace.consider(x, f"pin_path_{j}", a3)
        trace.log("pin_pass_end", pass_index=j, score=s, A3=a3, feasible=max(a3) <= ft.PIN_TOL)
        if j == 0:
            first = x, (max(a3) > ft.PIN_TOL, s if max(a3) <= ft.PIN_TOL else max(a3))
        elif first[1] < (max(a3) > ft.PIN_TOL, s if max(a3) <= ft.PIN_TOL else max(a3)):
            return first[0]
    return x


def kick(seed, space, mechanism, radius, rng):
    pairs = []
    if mechanism == "noise":
        v = rng.standard_normal(seed.size) + 1j * rng.standard_normal(seed.size)
    else:
        v = np.zeros_like(seed)
        for _ in range(3):
            pair = tuple(sorted(int(i) for i in rng.choice(8, 2, replace=False)))
            cut = ft.spec(pair)
            mat = rng.standard_normal((16, 16)) + 1j * rng.standard_normal((16, 16))
            v += ft.unflat(1j * (mat + mat.conj().T) @ ft.flat(seed, cut), cut)
            pairs.append(pair)
    v = space.project(v)
    v -= seed * np.vdot(seed, v)
    if ft.norm(v) < 1e-12:
        raise RuntimeError("empty kick tangent")
    return space.retract(np.sqrt(1 - radius**2) * seed + radius * ft.unit(v)), pairs


def escape(seed, seed_score, space, t0, budget, trace, shared):
    candidates = (("noise", 0.08), ("pair", 0.18), ("noise", 0.16))
    if shared:
        candidates += (("pair", 0.28),)
    best, best_x = seed_score, seed
    slot = budget / len(candidates)
    for j, (method, radius) in enumerate(candidates):
        start = t0 + j * slot
        x, pairs = kick(seed, space, method, radius, np.random.default_rng(611420 + j))
        trace.log("kick", trial=j, method=method, radius=radius, pairs=pairs,
                  overlap_sq=float(abs(np.vdot(seed, x))**2), score=trace.consider(x, "kick"))
        for i, (frac, tau) in enumerate(((0.32, 3e-2), (0.56, 3e-3), (0.75, 3e-4),
                                         (0.89, 3e-6))):
            x = ft.optimize(x, space, start + frac * slot, trace, tau, 0, None, f"kick_{j}_{i}")
        x = ft.bundle(x, space, start + slot, trace)
        s = trace.consider(x, "escape_endpoint")
        trace.log("kick_end", trial=j, score=s, delta_from_seed=s - seed_score,
                  overlap_sq=float(abs(np.vdot(seed, x))**2), A3=ft.weights3(x))
        if s < best:
            best, best_x = s, x
    return best_x


def run_cell(seed, space, trace, name, arm, budget, smoke):
    trace.cell = f"{name}_{space.name}_{arm}"
    trace.best = np.inf
    pin = arm == "pin"
    seed_a3 = ft.weights3(seed)
    baseline = trace.consider(seed, "cell_start", seed_a3 if pin else None)
    trace.log("cell_start", score=baseline, A3=seed_a3, budget=budget, order=space.order)
    t0 = time.monotonic()
    if pin:
        x = pin_path(seed, space, t0, budget, trace)
    elif arm == "escape":
        x = escape(seed, baseline, space, t0, budget, trace, shared=name == "shared")
    else:
        x = polish(seed, space, t0, budget, trace, arm)
    spent = round(time.monotonic() - t0, 3)
    a3 = ft.weights3(x)
    endpoint = trace.consider(x, "endpoint", a3 if pin else None)
    if arm != "escape" or not smoke:
        ft.diagnose(x, space, trace, pin=pin, spectra=not smoke)
    best = trace.best if np.isfinite(trace.best) else None
    trace.log("cell_end", score=endpoint, best=best, delta_from_seed=None if best is None else best - baseline,
              overlap_sq=float(abs(np.vdot(seed, x))**2), A3=a3, residual=space.residual(x),
              pin_feasible=max(a3) <= ft.PIN_TOL if pin else None, optimizer_seconds=spent)
    return best


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=float, default=210)
    parser.add_argument("--shared-seconds", type=float, default=380)
    parser.add_argument("--fit-seconds", type=float, default=65)
    parser.add_argument("--tag", default="session2")
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    if not (all(np.isfinite(t) and t > 0 for t in (args.seconds, args.shared_seconds, args.fit_seconds))
            and args.tag.isidentifier()):
        parser.error("positive finite budgets and an identifier tag are required")
    trace = ft.Trace(args.tag, save=not args.smoke)
    full = ft.Space("full")
    try:
        x, evo_score = seed_from(ft.ROOT / "evo" / "best_state.npy", "evo", trace)
        shared_path = ft.HERE.parent / "shared_best.npy"
        shared = seed_from(shared_path, "shared", trace) if shared_path.is_file() else None
        trace.baseline = evo_score
        trace.cell = "evo_witness"
        trace.best = np.inf
        ft.start_witness(x, trace)
        witnessed_score = trace.best
        setups = [(full, x)]
        try:
            twisted, y = ft.fit_twist(x, trace.log, args.fit_seconds)
        except RuntimeError as exc:
            trace.log("symmetry_unavailable", reason=str(exc))
        else:
            trace.log("symmetry_start", score=ft.score(y), order=twisted.order,
                      residual=twisted.residual(y), gauge="local-unitary")
            setups.append((twisted, y))
        primary = []
        for arm in ("escape", "plain", "barrier", "pin"):
            for space, seed in setups:
                primary.append(run_cell(seed, space, trace, "evo", arm, args.seconds, args.smoke))
        evo_best = min(v for v in (evo_score, witnessed_score, *primary) if v is not None)
        trace.cell = "evo_summary"
        trace.log("primary_end", best=evo_best, baseline=evo_score, delta=evo_best - evo_score,
                  full_and_twisted=len(setups) == 2, material_drop=evo_score - evo_best >= 1e-4)
        if shared is not None:
            sx, shared_score = shared
            for arm in ("escape", "plain"):
                run_cell(sx, full, trace, "shared", arm, args.shared_seconds, args.smoke)
            trace.cell = "shared_summary"
            trace.log("secondary_end", baseline=shared_score, job_best=trace.high)
        trace.cell = "summary"
        trace.log("job_end", best=trace.high)
    except Exception as exc:
        trace.log("job_error", kind=type(exc).__name__, message=str(exc))
        raise SystemExit(1) from None


if __name__ == "__main__":
    main()

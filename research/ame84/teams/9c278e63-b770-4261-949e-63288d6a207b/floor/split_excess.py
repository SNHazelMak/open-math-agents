import argparse
from decimal import Decimal
from itertools import combinations
import json
import math
import os
from pathlib import Path
import sys
import time

import numpy as np
from scipy.linalg.blas import zhemm, zherk
from scipy.optimize import minimize
from scipy.special import logsumexp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from engine.core import Problem

P = Problem(8, 4)
FLOOR = float(2 * Decimal(3).sqrt() - 3)
TOL = 2e-12
FP_TOL = 1e-8
MK = ((1, 2, 3), (0, 3, 4), (1, 4, 5), (0, 1, 6),
      (2, 5, 6), (2, 4, 7), (0, 5, 7), (3, 6, 7))
TRIPLES = tuple(combinations(range(8), 3))
DISJOINT = tuple((i, j) for i, j in combinations(range(len(MK)), 2)
                 if not set(MK[i]).intersection(MK[j]))
MODES = ("triple_unitary", "pair_unitary", "biased")


def spec(axes):
    order = tuple(axes) + tuple(i for i in range(8) if i not in axes)
    return order, np.argsort(order), 4 ** len(axes)


CUTS = tuple(spec(a) for a, _ in P.cuts)
MK_SPECS = tuple(map(spec, MK))
TRIPLE_SPECS = tuple(map(spec, TRIPLES))
DIAG = {d: np.diag_indices(d) for d in (64, 256)}


def unit(x):
    return np.ascontiguousarray(x / np.linalg.norm(x))


def score(x):
    return P.metrics(x.reshape(P.shape))["max_err"]


def loss_rows(x, specs, derivatives=False):
    vals = np.empty(len(specs))
    rows = np.empty((len(specs), x.size), dtype=x.dtype) if derivatives else None
    for i, (order, inv, d) in enumerate(specs):
        m = x.reshape(P.shape).transpose(order).reshape(d, -1)
        c = zherk(d, m, lower=1)
        c[DIAG[d]] -= 1
        diag = c.diagonal().real
        vals[i] = (2 * np.vdot(c, c).real - np.dot(diag, diag)) / d
        if derivatives:
            g = (4 * zhemm(1, c, m, lower=1)).reshape(P.shape).transpose(inv).ravel()
            rows[i] = g - np.vdot(x, g).real * x
    return vals, rows


def tag(triple):
    return "".join(map(str, triple))


def fingerprint(x):
    vals, _ = loss_rows(x, TRIPLE_SPECS)
    excesses = {tag(t): float(v) for t, v in zip(TRIPLES, vals)}
    mk = {tag(t): excesses[tag(t)] for t in MK}
    nonmax = {t: v for t, v in excesses.items() if v > FP_TOL}
    return {
        "nonmax_triples": nonmax,
        "mk_excess": mk,
        "mk_spread": max(mk.values()) - min(mk.values()),
        "off_mk_max": max(v for t, v in excesses.items() if t not in mk),
        "off_mk_total": sum(v for t, v in excesses.items() if t not in mk),
        "same_support": nonmax.keys() == mk.keys(),
    }


class Trace:
    def __init__(self, smoke):
        self.start = time.monotonic()
        self.path = HERE / ("smoke_state.npy" if smoke else "best_state.npy")
        self.stream = (HERE / ("smoke.jsonl" if smoke else "session1.jsonl")).open(
            "w", encoding="utf-8", buffering=1)
        self.best = math.inf
        self.route = "seed"
        self.routes = {}

    def log(self, event, **fields):
        print(json.dumps(dict(event=event, t=round(time.monotonic() - self.start, 3),
                              route=self.route, **fields), allow_nan=False), file=self.stream)

    def consider(self, x, stage, s=None):
        if s is None:
            s = score(x)
        if not math.isfinite(s):
            raise FloatingPointError(f"Non-finite canonical score at {stage}")
        if self.route != "seed":
            data = self.routes[self.route]
            if s < data["best"]:
                data.update(best=s, best_x=x, best_stage=stage)
        if s < self.best:
            tmp = self.path.with_suffix(".new.npy")
            np.save(tmp, x.reshape(P.shape), allow_pickle=False)
            os.replace(tmp, self.path)
            self.best = s
            self.log("record", stage=stage, score=s, below_literal=s < FLOOR,
                     below_resolved=s < FLOOR - TOL, fingerprint=fingerprint(x))
        return s

    def endpoint(self, x, stage, s=None, **fields):
        s = self.consider(x, stage, s)
        self.log("endpoint", stage=stage, score=s, below_literal=s < FLOOR,
                 below_resolved=s < FLOOR - TOL, fingerprint=fingerprint(x), **fields)
        return s


def contrast_profile(rng, turn, matching=None):
    if matching is not None:
        order = rng.permutation(len(DISJOINT))
        profile = np.zeros(len(MK))
        if matching == "within":
            i, j = DISJOINT[order[0]]
            profile[i], profile[j] = 1, -1
        else:
            profile[list(DISJOINT[order[0]])] = 1
            profile[list(DISJOINT[order[1]])] = -1
        return profile / np.linalg.norm(profile)
    p = rng.permutation(len(MK))
    profile = np.zeros(len(MK))
    k = (1, 2, 4)[turn % 3]
    profile[p[:k]], profile[p[-k:]] = 1, -1
    return profile / np.linalg.norm(profile)


def split_value(vals, profile):
    centered = vals - vals.mean()
    return float((centered @ centered) / (2 * len(MK)) + 0.06 * (profile @ centered))


def kick(x, axes, theta, rng, profile):
    order, inv, d = spec(axes)
    m = x.reshape(P.shape).transpose(order).reshape(d, -1)
    best = -math.inf
    for _ in range(6):
        h = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        eig, basis = np.linalg.eigh(h + h.conj().T)
        for sign in (1, -1):
            u = (basis * np.exp(1j * sign * theta * eig / np.std(eig))) @ basis.conj().T
            y = unit((u @ m).reshape(P.shape).transpose(inv).ravel())
            vals, _ = loss_rows(y, MK_SPECS)
            quality = split_value(vals, profile)
            if quality > best:
                best, candidate = quality, y
    return candidate


class Deadline(Exception):
    pass


def objective(raw, tau, bias=None):
    n = np.linalg.norm(raw)
    y = raw / n
    vals, rows = loss_rows(y, CUTS, True)
    sm = tau * logsumexp(vals / tau)
    g = np.exp((vals - sm) / tau) @ rows
    f = sm
    if bias is not None:
        profile, strength, cap, multiplier = bias
        v, r = loss_rows(y, MK_SPECS, True)
        violation = max(0.0, sm - cap**2)
        f += multiplier * violation**2 / 2 - strength * split_value(v, profile)
        g = (1 + multiplier * violation) * g
        g -= strength * (((v - v.mean()) / len(MK) + 0.06 * profile) @ r)
    return float(f), np.ascontiguousarray(g / n).view(np.float64)


def smooth(x, start_score, tau, stop, trace, stage, bias=None):
    last, steps = x, 0
    feasible, rank = x, -math.inf
    if bias is not None:
        vals, _ = loss_rows(x, MK_SPECS)
        rank = split_value(vals, bias[0])
        if start_score > bias[2]:
            raise ValueError("Biased descent requires a feasible anchor")

    def fun(packed):
        if time.monotonic() >= stop:
            raise Deadline
        return objective(packed.view(np.complex128), tau, bias)

    def callback(intermediate_result):
        nonlocal last, steps, feasible, rank
        last = unit(intermediate_result.x.view(np.complex128))
        s = trace.consider(last, stage)
        steps += 1
        if bias is not None and s <= bias[2]:
            vals, _ = loss_rows(last, MK_SPECS)
            quality = split_value(vals, bias[0])
            if quality > rank:
                feasible, rank = last, quality

    try:
        r = minimize(fun, x.view(np.float64), jac=True, method="L-BFGS-B", callback=callback,
                     options={"maxcor": 10, "maxls": 25, "ftol": 1e-15, "gtol": 1e-10})
        status = str(r.message)
    except Deadline:
        status = "budget"
    fields = dict(tau=tau, steps=steps, status=status)
    if bias is not None:
        trace.endpoint(last, f"{stage}_raw", cap=bias[2], **fields)
        last = feasible
        fields.update(cap=bias[2], split_reward=rank)
    s = trace.endpoint(last, stage, **fields)
    return last, s


def minimax(x, sx, stop, trace):
    eta = 0.2
    steps = rejected = 0
    while time.monotonic() < stop:
        vals, rows = loss_rows(x, CUTS, True)
        gram = (rows @ rows.conj().T).real
        scale = max(float(gram.diagonal().max()), 1e-30)
        offsets = vals.max() - vals
        a = gram / scale
        n = len(vals)
        moved = False
        for _ in range(12):
            if time.monotonic() >= stop:
                break
            b = offsets / (eta * scale)
            r = minimize(lambda w: (0.5 * w @ a @ w + b @ w, a @ w + b),
                         np.eye(n)[int(np.argmin(b))], jac=True,
                         method="SLSQP", bounds=[(0, 1)] * n,
                         constraints=[{"type": "eq", "fun": lambda w: w.sum() - 1,
                                       "jac": lambda w: np.ones(n)}],
                         options={"ftol": 1e-13, "maxiter": 80})
            w = np.maximum(r.x, 0)
            if not np.isfinite(w).all() or not w.sum() > 0:
                break
            w /= w.sum()
            predicted = float(np.min(offsets + eta * (gram @ w)))
            if predicted <= 2e-15:
                break
            y = unit(x - eta * (w @ rows))
            sy = trace.consider(y, "minimax")
            actual = sx**2 - sy**2
            if actual >= 0.1 * predicted:
                x, sx = y, sy
                steps += 1
                moved = True
                eta = min(2.0, eta * (1.6 if actual > 0.65 * predicted else 1))
                break
            eta *= 0.45
            rejected += 1
        if not moved:
            break
    trace.endpoint(x, "minimax", sx, steps=steps, rejected=rejected)
    return x, sx


def append_outcome(trace, summary, elapsed):
    lines = ["", "### Queued run outcome", "",
             f"- **Numerical (engine-scored):** {elapsed:.1f} s; checkpoint `{trace.best:.17g}`; "
             f"strictly below the computed threshold: {trace.best < FLOOR}; "
             f"below it by more than `{TOL:g}`: {trace.best < FLOOR - TOL}."]
    for mode, stats in summary.items():
        lines.append(f"- **Numerical:** `{mode}`: {stats['trials']} completed; best "
                     f"`{stats['best']}`; {stats['below_resolved']} resolved improvements; "
                     f"minimax endpoints: {stats['changed_support']} changed support, "
                     f"{stats['split_same_support']} split with unchanged support "
                     f"(both at `{FP_TOL:g}` tolerance).")
    lines.extend(["- Reproduce with the production command above; inspect `session1.jsonl` "
                  "(`endpoint`, `record`, `job_end`) and re-score `best_state.npy`.", ""])
    with (HERE / "notebook.md").open("a", encoding="utf-8") as out:
        out.write("\n".join(lines))


def run(args):
    trace = Trace(args.smoke)
    deadline = trace.start + args.seconds
    rng = np.random.default_rng(args.seed)
    summary = {m: dict(trials=0, best=None, below_resolved=0, changed_support=0,
                       split_same_support=0) for m in MODES}
    try:
        seeds = []
        for path in (ROOT / "evo" / "best_state.npy", HERE.parent / "shared_best.npy"):
            if path.exists():
                x = np.asarray(np.load(path, allow_pickle=False), dtype=np.complex128)
                if x.shape != P.shape or not np.isfinite(x).all() or not np.linalg.norm(x):
                    raise ValueError(f"Invalid warm start: {path}")
                x = unit(x.ravel())
                s = score(x)
                seeds.append((s, path, x))
                trace.log("seed", path=str(path.relative_to(ROOT)), score=s, fingerprint=fingerprint(x))
        sx, path, anchor = min(seeds, key=lambda entry: entry[0])
        trace.endpoint(anchor, "seed", sx, path=str(path.relative_to(ROOT)))
        turns = 0
        order = rng.permutation(len(MK))
        budget = args.trial_seconds
        while deadline - time.monotonic() >= (min(3, budget / 2) if args.smoke else 15) and (
                args.max_trials is None or turns < args.max_trials):
            cycle, arm = divmod(turns, len(MODES))
            mode = MODES[arm]
            trace.route = f"{turns:03d}:{mode}"
            trace.routes[trace.route] = dict(best=math.inf)
            t0 = time.monotonic()
            span = min(deadline - t0, budget)
            matching = None if mode != "biased" or cycle < 2 else (
                "within" if cycle % 3 == 1 else "between")
            profile = contrast_profile(rng, cycle + arm, matching)
            block = MK[order[(cycle + 3 * arm) % len(MK)]]
            setup = dict(mode=mode, mk_block=tag(block), contrast=profile.tolist())
            if mode == "biased":
                cap = sx + (0.018, 0.042, 0.085, 0.13, 0.025, 0.060)[cycle % 6]
                strength = (1.0, 2.0, 3.5, 5.5, 1.65, 3.0)[cycle % 6]
                trace.log("route_start", **setup, cap=cap, strength=strength, matching=matching)
                y, sy = smooth(anchor, sx, 0.002, t0 + 0.43 * span, trace, "biased",
                               (profile, strength, cap, 5000.0))
                phases = ((0.62, 0.004), (0.77, 0.0004), (0.88, 0.000025))
            else:
                axes = block if mode == "triple_unitary" else tuple(combinations(block, 2))[cycle % 3]
                theta = (0.13, 0.30, 0.54, 0.85, 0.21, 0.67)[cycle % 6]
                trace.log("route_start", **setup, axes=list(axes), theta=theta)
                y = kick(anchor, axes, theta, rng, profile)
                sy = trace.endpoint(y, "kick", overlap_sq=float(abs(np.vdot(anchor, y))**2))
                phases = ((0.36, 0.006), (0.60, 0.00065), (0.78, 0.00003))
            for idx, (fraction, tau) in enumerate(phases):
                y, sy = smooth(y, sy, tau, t0 + fraction * span, trace, f"smooth_{idx}")
            data = trace.routes[trace.route]
            # Polish the best point seen, unless a still-biased iterate would jump past the re-descent.
            if data["best_stage"].startswith("smooth") and data["best"] < sy:
                y, sy = data["best_x"], data["best"]
            end, _ = minimax(y, sy, t0 + span, trace)
            fp = fingerprint(end)
            best = trace.endpoint(data["best_x"], "route_best", data["best"],
                                  best_stage=data["best_stage"])
            del data["best_x"]
            stats = summary[mode]
            stats["trials"] += 1
            stats["best"] = best if stats["best"] is None else min(stats["best"], best)
            stats["below_resolved"] += int(best < FLOOR - TOL)
            stats["changed_support"] += int(not fp["same_support"])
            stats["split_same_support"] += int(fp["same_support"] and fp["mk_spread"] > FP_TOL)
            trace.log("route_end", **stats)
            turns += 1
        if not args.smoke:
            append_outcome(trace, summary, time.monotonic() - trace.start)
    finally:
        trace.log("job_end", threshold=FLOOR, resolution=TOL, fingerprint_tol=FP_TOL,
                  best=trace.best if math.isfinite(trace.best) else None,
                  below_literal=trace.best < FLOOR, below_resolved=trace.best < FLOOR - TOL,
                  modes=summary)
        trace.stream.close()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=814253)
    parser.add_argument("--seconds", type=float, default=2580)
    parser.add_argument("--trial-seconds", type=float, default=146)
    parser.add_argument("--max-trials", type=int)
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    if not (0 < args.seconds <= (170 if args.smoke else 2610) and args.trial_seconds > 0):
        parser.error("Specify a valid wall-time budget")
    run(args)


if __name__ == "__main__":
    main()

import argparse
import json
import os
from pathlib import Path
import sys
import time

import numpy as np
from scipy.linalg.blas import zhemm, zherk
from scipy.optimize import minimize
from scipy.special import softmax, logsumexp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from engine.core import Problem

P = Problem(8, 4)
CUTS = [(axes + other, np.argsort(axes + other)) for axes, other in P.cuts]
DIAG = np.diag_indices(P.D)
METHODS = ("pair", "frame", "schmidt", "interpolate", "crossover")
ANGLES = {"pair": (0.34, 0.54, 0.76, 0.96),
          "frame": (0.49, 0.72, 0.97, 1.25),
          "schmidt": (0.68, 1.1, 1.45, 0.85)}


def norm(x):
    return float(np.linalg.norm(x.ravel()))


def unit(x):
    return np.ascontiguousarray(x / norm(x))


def score(x):
    return P.metrics(x.reshape(P.shape))["max_err"]


def phase_match(x, y):
    z = np.vdot(x, y)
    return y * (z.conjugate() / abs(z)) if abs(z) > 1e-15 else y


def matrix(x, axes):
    axes = tuple(axes)
    order = axes + tuple(i for i in range(8) if i not in axes)
    m = x.reshape(P.shape).transpose(order).reshape(4 ** len(axes), -1)
    return m, np.argsort(order)


def gate(x, axes, u):
    m, inv = matrix(x, axes)
    return (u @ m).reshape(P.shape).transpose(inv).ravel()


def rotation(rng, dim, angle):
    a = rng.standard_normal((dim, dim)) + 1j * rng.standard_normal((dim, dim))
    eig, v = np.linalg.eigh(a + a.conj().T)
    return (v * np.exp(1j * angle * eig / np.std(eig))) @ v.conj().T


def align(anchor, donor, sweeps=10):
    """Coordinate ascent of overlap over product unitaries, starting at identity."""
    y = phase_match(anchor, donor)
    for _ in range(sweeps):
        before = abs(np.vdot(anchor, y))
        for i in range(8):
            a, _ = matrix(anchor, [i])
            b, _ = matrix(y, [i])
            u, _, vh = np.linalg.svd(a @ b.conj().T)
            y = gate(y, [i], u @ vh)
        if abs(np.vdot(anchor, y)) - before < 1e-9:
            break
    return phase_match(anchor, unit(y))


def residuals(x, derivatives=False):
    """Squared cut losses and tangent derivatives; used only to guide proposals and descent."""
    vals = np.empty(len(CUTS))
    rows = np.empty((len(CUTS), x.size), dtype=x.dtype) if derivatives else None
    for i, (order, inv) in enumerate(CUTS):
        m = x.reshape(P.shape).transpose(order).reshape(P.D, P.D)
        c = zherk(P.D, m, lower=1)
        c[DIAG] -= 1
        diag = c.diagonal().real
        vals[i] = (2 * np.vdot(c, c).real - np.dot(diag, diag)) / P.D
        if derivatives:
            g = (4 * zhemm(1, c, m, lower=1)).reshape(P.shape).transpose(inv).ravel()
            rows[i] = g - np.vdot(x, g).real * x
    return vals, rows


def proposal(x, method, gain, rng, donor=None):
    vals, _ = residuals(x)
    j = int(rng.choice(np.argsort(vals)[-5:]))
    left, right = P.cuts[j]
    if rng.random() < 0.5:
        left, right = right, left
    info = {"cut": left, "other": right, "strength": gain}
    if method == "pair":
        pair = [int(rng.choice(left)), int(rng.choice(right))]
        info["pair"] = pair
        y = gate(x, pair, rotation(rng, 16, gain))
    elif method == "interpolate":
        y = (1 - gain) * x + gain * donor
    else:
        m, inv = matrix(x, left)
        u, s, vh = np.linalg.svd(m, full_matrices=False)
        if method == "frame":
            site = int(rng.choice(left))
            k = rng.choice(P.D, P.D // 2, replace=False)
            block = (u[:, k] * s[k]) @ vh[k]
            block = block.reshape(P.shape).transpose(inv).ravel()
            y = x - block + gate(block, [site], rotation(rng, 4, gain))
            info.update(site=site, controlled_rank=len(k))
        elif method == "schmidt":
            size = int(rng.choice((48, 80, 112)))
            k = rng.choice(P.D, size, replace=False)
            q = rotation(rng, size, gain)
            block = (u[:, k] * s[k]) @ vh[k]
            y = m - block + ((u[:, k] @ q) * s[k]) @ vh[k]
            y = y.reshape(P.shape).transpose(inv).ravel()
            info["reset_rank"] = size
        elif method == "crossover":
            k = rng.choice(P.D, P.D // 2, replace=False)
            a = u[:, k]
            b, _ = matrix(donor, left)
            y = m + gain * (a @ (a.conj().T @ (b - m)))
            y = y.reshape(P.shape).transpose(inv).ravel()
            info["exchanged_rank"] = len(k)
        else:
            raise ValueError(method)
    y = unit(y)
    overlap = min(1.0, float(abs(np.vdot(x, y)) ** 2))
    info["overlap_sq"] = overlap
    return y, info


class Trace:
    def __init__(self, smoke):
        self.start = time.monotonic()
        self.path = HERE / ("s1_smoke.jsonl" if smoke else "session1.jsonl")
        self.output = HERE / ("s1_smoke.npy" if smoke else "best_state.npy")
        self.best = np.inf
        self.x = None
        self.record_method = None
        self.trial_best = np.inf
        self.trial_x = None
        self.trial = None
        self.method = "seed"
        self.path.write_text("", encoding="utf-8")

    def log(self, event, **fields):
        with self.path.open("a", encoding="utf-8") as f:
            f.write(json.dumps(dict(event=event, elapsed=round(time.monotonic() - self.start, 3),
                                    trial=self.trial, method=self.method, **fields),
                               allow_nan=False) + "\n")

    def consider(self, x, stage):
        y = unit(x).reshape(P.shape)
        s = score(y)
        if not np.isfinite(s):
            raise FloatingPointError("nonfinite max cut error")
        if s < self.best:
            tmp = self.output.with_suffix(".new.npy")
            with tmp.open("wb") as f:
                np.save(f, y, allow_pickle=False)
                f.flush()
                os.fsync(f.fileno())
            os.replace(tmp, self.output)
            self.x, self.best, self.record_method = y.ravel(), s, self.method
            self.log("record", stage=stage, score=s)
        if s < self.trial_best:
            self.trial_x, self.trial_best = y.ravel(), s
        return s


def summarize(stats):
    def rate(a, n):
        return a / n if n else None

    return {name: dict(d, acceptance_rate=rate(d["accepted"], d["attempted"]),
                       chain_acceptance_rate=rate(d["chain_accepted"], d["chain_attempted"]))
            for name, d in stats.items()}


class Deadline(Exception):
    pass


def smooth(x, tau, stop, trace):
    steps = 0
    last = x

    def objective(packed):
        if time.monotonic() >= stop:
            raise Deadline
        raw = packed.view(np.complex128)
        n = norm(raw)
        y = raw / n
        vals, rows = residuals(y, derivatives=True)
        weights = softmax(vals / tau)
        return float(tau * logsumexp(vals / tau)), ((weights @ rows) / n).view(np.float64)

    def callback(intermediate_result):
        nonlocal steps, last
        last = unit(intermediate_result.x.view(np.complex128))
        trace.consider(last, f"smooth_{tau:g}")
        steps += 1

    try:
        r = minimize(objective, np.ascontiguousarray(x).view(np.float64), jac=True,
                     method="L-BFGS-B", callback=callback,
                     options={"maxcor": 12, "maxls": 30, "ftol": 2e-15, "gtol": 1e-10})
        status = str(r.message)
    except Deadline:
        status = "budget"
    trace.log("smooth_end", tau=tau, steps=steps, status=status, candidate_best=trace.trial_best)
    return last


def bundle(x, sx, stop, trace):
    eta = 0.2
    steps = rejected = 0
    while time.monotonic() < stop:
        vals, rows = residuals(x, derivatives=True)
        gram = (rows @ rows.conj().T).real
        scale = max(float(np.max(gram.diagonal())), 1e-30)
        offsets = vals.max() - vals
        a = gram / scale
        moved = False
        for _ in range(16):
            if time.monotonic() >= stop:
                break
            b = offsets / (eta * scale)
            r = minimize(lambda w: (0.5 * w @ a @ w + b @ w, a @ w + b),
                         np.eye(len(b))[int(np.argmin(b))], jac=True,
                         method="SLSQP", bounds=[(0, 1)] * len(b),
                         constraints=[{"type": "eq", "fun": lambda w: w.sum() - 1,
                                       "jac": lambda w: np.ones_like(w)}],
                         options={"ftol": 1e-13, "maxiter": 100})
            w = np.maximum(r.x, 0)
            if not np.all(np.isfinite(w)) or w.sum() <= 0:
                break
            w /= w.sum()
            predicted = float(np.min(offsets + eta * gram @ w))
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
    trace.log("minimax_end", steps=steps, rejected=rejected, endpoint=sx,
              candidate_best=trace.trial_best)


def descend(y, stop, trace):
    start = time.monotonic()
    for fraction, tau in ((0.30, 8e-3), (0.53, 8e-4), (0.77, 3e-5)):
        y = smooth(y, tau, start + fraction * (stop - start), trace)
    bundle(trace.trial_x, trace.trial_best, stop, trace)
    return trace.trial_x, trace.trial_best


def load_seed(path):
    raw = np.load(path, allow_pickle=False)
    size = norm(raw)
    if raw.shape != P.shape or not np.isfinite(size) or size == 0:
        raise ValueError(f"invalid seed: {path}")
    return unit(np.asarray(raw, dtype=np.complex128)).ravel()


def run(args):
    trace = Trace(args.smoke)
    rng = np.random.default_rng(args.seed)
    deadline = trace.start + args.seconds
    trace.log("job_start", seed=args.seed, seconds=args.seconds, hop_seconds=args.hop_seconds)
    try:
        active = [("evo", ROOT / "evo" / "best_state.npy")]
        shared = HERE.parent / "shared_best.npy"
        if shared.is_file():
            active.append(("shared", shared))
        anchors = {}
        for name, path in active:
            x = load_seed(path)
            anchors[name] = (x, trace.consider(x, name))
            trace.log("seed", name=name, score=anchors[name][1])
        root_x, root_s = anchors["evo"]
        chain_x, chain_s = trace.x, trace.best
        chain_source = "better_warm_start"
        donors = []
        for label in ("0.4894", "0.5059"):
            x = load_seed(ROOT / "evo" / f"best_state_prev_{label}.npy")
            s = trace.consider(x, label)
            trace.log("seed", name=label, score=s)
            donors.append((label, x))
        # Repeated balanced blocks. The first is a matched comparison from evo.
        stats = {m: dict(attempted=0, accepted=0, uphill=0, improved=0, record_hits=0,
                         chain_attempted=0, chain_accepted=0, material_record_hits=0,
                         below_initial=0, best=None) for m in METHODS}
        initial = trace.best
        for j in range(args.max_hops):
            remaining = deadline - time.monotonic()
            if remaining < 0.85 * args.hop_seconds:
                break
            stop = min(time.monotonic() + args.hop_seconds, deadline)
            cycle, arm = divmod(j, len(METHODS))
            method = METHODS[arm]
            trace.trial, trace.method = j, method
            trace.trial_best, trace.trial_x = np.inf, None
            if cycle == 0:
                x, sx, anchor_source = root_x, root_s, "incumbent_control"
            else:
                if arm == 0 and cycle % 2 == 0:
                    chain_x, chain_s, chain_source = trace.x, trace.best, "record_restart"
                x, sx, anchor_source = chain_x, chain_s, chain_source
            donor = None
            info = {}
            if method in ("interpolate", "crossover"):
                donor_name, raw_donor = donors[(cycle + int(method == "crossover")) % len(donors)]
                donor = align(x, raw_donor)
                info.update(donor=donor_name, raw_overlap_sq=float(abs(np.vdot(x, raw_donor))**2),
                            aligned_overlap_sq=float(abs(np.vdot(x, donor))**2))
                gain = (0.35, 0.53, 0.70)[cycle % 3] if method == "interpolate" else (0.65, 0.85, 1.0)[cycle % 3]
            else:
                gain = ANGLES[method][(cycle + arm) % 4]
            before = trace.best
            progress = np.clip((time.monotonic() - trace.start) / args.seconds, 0, 1)
            temp = float(0.025 * (0.0004 / 0.025) ** progress)
            y, details = proposal(x, method, gain, rng, donor)
            kicked = trace.consider(y, "kick")
            trace.log("hop_start", anchor=sx, anchor_source=anchor_source, temperature=temp,
                      score=kicked, **details, **info)
            y, sy = descend(y, stop, trace)
            delta = sy - sx
            probability = float(np.exp(-max(delta, 0.0) / temp))
            u = float(rng.random())
            accepted = u < probability
            if cycle > 0 and accepted:
                chain_x, chain_s, chain_source = y, sy, f"trial_{j}"
            if j == len(METHODS) - 1:
                chain_x, chain_s, chain_source = trace.x, trace.best, "post_control_record"
            data = stats[method]
            data["attempted"] += 1
            data["accepted"] += int(accepted)
            data["chain_attempted"] += int(cycle > 0)
            data["chain_accepted"] += int(cycle > 0 and accepted)
            data["uphill"] += int(accepted and delta > 0)
            data["improved"] += int(delta < 0)
            data["record_hits"] += int(trace.best < before)
            data["material_record_hits"] += int(before - trace.best >= 1e-4)
            data["below_initial"] += int(sy < initial)
            data["best"] = sy if data["best"] is None else min(sy, data["best"])
            trace.log("hop_end", candidate=sy, delta=delta, accepted=accepted,
                      feeds_chain=cycle > 0 and accepted, probability=probability, draw=u,
                      record_gain=before - trace.best, record=trace.best,
                      overlap_sq=min(1.0, float(abs(np.vdot(x, y))**2)))
            trace.log("acceptance", stats=summarize(stats))
        trace.log("job_end", best=trace.best, initial=initial, incumbent=root_s,
                  record_method=trace.record_method, stats=summarize(stats))
        if not args.smoke:
            with (HERE / "notebook.md").open("a", encoding="utf-8") as f:
                f.write("\n### Queued run outcome\n\n")
                f.write(f"- **Numerical (engine-scored):** Seed best `{initial:.17g}`; "
                        f"saved best `{trace.best:.17g}` (source `{trace.record_method}`). "
                        "Reproduce with the queued command above; inspect `session1.jsonl` "
                        "for the trajectory and use the independent re-score command.\n")
                for name, d in stats.items():
                    total = d["attempted"]
                    rate = f"{d['accepted'] / total:.1%}" if total else "n/a"
                    f.write(f"- **Numerical:** `{name}` accepted {d['accepted']}/{total} ({rate}), "
                            f"{d['chain_accepted']}/{d['chain_attempted']} on-chain, "
                            f"{d['uphill']} uphill; {d['record_hits']} record-lowering trials "
                            f"({d['material_record_hits']} with at least `1e-4` gain). "
                            "See `acceptance` in `session1.jsonl`.\n")
    except Exception as exc:
        trace.log("job_error", kind=type(exc).__name__, message=str(exc))
        return 1
    return 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=841207)
    parser.add_argument("--seconds", type=float, default=2600)
    parser.add_argument("--hop-seconds", type=float, default=95)
    parser.add_argument("--max-hops", type=int, default=1000)
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    if not (0 < args.hop_seconds <= args.seconds <= 2610 and args.max_hops > 0):
        parser.error("require positive hop/job budgets, with job <= 2610 seconds")
    if args.smoke:
        args.seconds = min(args.seconds, 68)
        args.hop_seconds = min(args.hop_seconds, 6)
        args.max_hops = min(args.max_hops, 10)
    return run(args)


if __name__ == "__main__":
    raise SystemExit(main())

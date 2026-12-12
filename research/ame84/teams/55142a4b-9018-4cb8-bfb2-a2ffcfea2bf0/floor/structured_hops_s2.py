import argparse
import json
import time
import traceback

import numpy as np

from structured_hops import (
    HERE, METHODS, P, ROOT, Trace, align, bundle, gate, load_seed, matrix,
    norm, phase_match, residuals, rotation, smooth, unit,
)

RECORD_TOL = 2e-12
MATERIAL = 1e-4
STRENGTHS = {
    "pair": (1.45, 1.95, 1.05, 1.70, 2.30),
    "frame": (1.65, 2.15, 1.25, 1.95, 2.50),
    "schmidt": (1.45, 1.95, 1.15, 1.70, 2.35),
    "interpolate": (0.48, 0.70, 0.34, 0.60, 0.82),
    "crossover": (0.90, 1.00, 0.78, 1.00, 0.94),
}


class SessionTrace(Trace):
    def __init__(self, smoke):
        self.start = time.monotonic()
        self.path = HERE / ("s2_smoke.jsonl" if smoke else "session2.jsonl")
        self.output = HERE / ("s2_smoke.npy" if smoke else "best_state.npy")
        self.best = self.trial_best = np.inf
        self.x = self.trial_x = self.record_method = self.trial = None
        self.method = "seed"
        self.path.write_text("", encoding="utf-8")


def overlap(x, y):
    return min(1., float(abs(np.vdot(x, y)) ** 2))


def haar(rng, dim):
    a = rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))
    q, r = np.linalg.qr(a)
    return q * (r.diagonal() / abs(r.diagonal()))


def pick_cut(x, rng, seen):
    vals, _ = residuals(x)
    gap = max(3e-5, 0.08 * np.ptp(vals))
    eligible = np.flatnonzero(vals >= vals.max() - gap)
    # A flat cut profile supplies no ranking; prefer cuts not yet tried by this arm.
    least = min(seen.get(int(i), 0) for i in eligible)
    j = int(rng.choice([i for i in eligible if seen.get(int(i), 0) == least]))
    seen[j] = least + 1
    left, right = P.cuts[j]
    if rng.random() < 0.5:
        left, right = right, left
    return left, right, len(eligible)


def hop(x, method, gain, cycle, rng, seen, donor=None):
    left, right, active = pick_cut(x, rng, seen)
    info = dict(cut=left, other=right, active_cuts=active, strength=gain)
    if method in ("pair", "frame"):
        i = int(rng.choice(left))
        j = int(rng.choice(right))
        info["sites"] = [i, j]
        if method == "pair":
            u = haar(rng, 16) if cycle % 5 == 4 else rotation(rng, 16, gain)
            info["operator"] = "haar" if cycle % 5 == 4 else "rotation"
        else:
            # Re-randomize i only in a randomly chosen local-frame sector of j.
            rank = (2, 3, 2, 3, 2)[cycle % 5]
            v = haar(rng, 4)[:, :rank]
            p = v @ v.conj().T
            w = rotation(rng, 4, gain)
            u = np.eye(16) + np.kron(w - np.eye(4), p)
            info["control_rank"] = rank
        y = gate(x, [i, j], u)
    elif method == "interpolate":
        z = phase_match(x, donor)
        theta = np.arccos(np.sqrt(overlap(x, z)))
        if theta < 1e-7:
            y = (1 - gain) * x + gain * z
        else:
            y = (np.sin((1 - gain) * theta) * x + np.sin(gain * theta) * z) / np.sin(theta)
    else:
        m, inv = matrix(x, left)
        u, s, vh = np.linalg.svd(m, full_matrices=False)
        if method == "schmidt":
            # Mix well and poorly populated modes so large rotations cannot hide in the tail.
            half = (64, 88, 48, 72, 96)[cycle % 5]
            k = np.r_[rng.choice(P.D // 2, half, replace=False),
                      rng.choice(np.arange(P.D // 2, P.D), half, replace=False)]
            q = rotation(rng, len(k), gain)
            a, b = u[:, k], vh[k]
            block = (a * s[k]) @ b
            if cycle % 2:
                # Keep the selected-cut spectrum but reset bases on both sides.
                b = rotation(rng, len(k), 0.85 * gain) @ b
                reset = s[k]
            else:
                # Equalize the selected block without changing its squared norm.
                reset = np.full(len(k), norm(s[k]) / np.sqrt(len(k)))
            y = m - block + ((a @ q) * reset) @ b
            info.update(reset_rank=len(k), spectrum="kept" if cycle % 2 else "flattened_block")
        else:
            rank = (128, 168, 112, 192, 144)[cycle % 5]
            # Alternate which Schmidt basis defines the donor's crossover sector.
            k = rng.choice(P.D, rank, replace=False)
            b, _ = matrix(donor, left)
            if cycle % 2:
                a = vh[k].conj().T
                y = m + gain * (((b - m) @ a) @ a.conj().T)
            else:
                a = u[:, k]
                y = m + gain * (a @ (a.conj().T @ (b - m)))
            info.update(exchanged_rank=rank, sector="right" if cycle % 2 else "left")
        y = y.reshape(P.shape).transpose(inv).ravel()
    y = unit(y)
    return y, dict(info, seed_overlap_sq=overlap(x, y))


def descend(y, stop, trace, high_tau):
    start = time.monotonic()
    for fraction, tau in ((0.30, high_tau), (0.53, 5e-4), (0.78, 2e-5)):
        y = smooth(y, tau, start + fraction * (stop - start), trace)
    bundle(trace.trial_x, trace.trial_best, stop, trace)
    return trace.trial_x, trace.trial_best


def summarize(stats):
    return {name: dict(d, acceptance_rate=d["accepted"] / d["attempts"] if d["attempts"] else None)
            for name, d in stats.items()}


def append_outcome(initial, trace, stats):
    with (HERE / "notebook.md").open("a", encoding="utf-8") as f:
        f.write("\n### Session 2 queued outcome\n\n")
        f.write(f"- **Numerical (engine-scored):** Seed `{initial:.17g}`; "
                f"saved best `{trace.best:.17g}`, source `{trace.record_method}`. "
                "Re-run `job_s2.json` and independently re-score as above. "
                "For the attempted/accepted counts see `session2.jsonl`.\n")
        for name, d in summarize(stats).items():
            rate = "n/a" if d["acceptance_rate"] is None else f"{d['acceptance_rate']:.1%}"
            f.write(f"- **Numerical:** `{name}` accepted {d['accepted']}/{d['attempts']} "
                    f"({rate}), {d['uphill']} uphill; {d['record_hits']} canonical record-lowering "
                    f"trials ({d['non_roundoff_records']} beyond `{RECORD_TOL:g}`, "
                    f"{d['material_records']} at least `{MATERIAL:g}`), best `{d['best']}`. "
                    "Inspect the last `acceptance` in `session2.jsonl`.\n")


def run(args):
    trace = SessionTrace(args.smoke)
    rng = np.random.default_rng(args.seed)
    deadline = trace.start + args.seconds
    stats = {m: dict(attempts=0, accepted=0, uphill=0, record_hits=0,
                     non_roundoff_records=0, material_records=0, best=None)
             for m in METHODS}
    seen = {m: {} for m in METHODS}
    trace.log("job_start", seed=args.seed, seconds=args.seconds, hop_seconds=args.hop_seconds)
    try:
        shared = HERE.parent / "shared_best.npy"
        sources = [("evo", ROOT / "evo" / "best_state.npy")]
        if shared.is_file():
            sources.append(("shared", shared))
        sources.extend((label, ROOT / "evo" / f"best_state_prev_{label}.npy")
                       for label in ("0.4894", "0.5059"))
        seeds = {}
        for label, path in sources:
            x = load_seed(path)
            s = trace.consider(x, label)
            seeds[label] = (x, s)
            trace.log("seed", name=label, score=s)
        initial = trace.best
        x, sx = trace.x, initial
        anchor = min(seeds, key=lambda label: seeds[label][1])
        for j in range(args.max_hops):
            now = time.monotonic()
            if deadline - now < 0.65 * args.hop_seconds:
                break
            stop = min(now + args.hop_seconds, deadline)
            cycle, arm = divmod(j, len(METHODS))
            method = METHODS[arm]
            trace.trial, trace.method = j, method
            trace.trial_best, trace.trial_x = np.inf, None
            if cycle and cycle % 3 == 0 and arm == 0:
                x, sx, anchor = trace.x, trace.best, "global_restart"
                trace.log("restart", score=sx)
            before = trace.best
            progress = np.clip((now - trace.start) / args.seconds, 0, 1)
            temperature = float(0.045 * (0.0015 / 0.045) ** progress)
            gain = STRENGTHS[method][cycle % 5]
            donor = None
            info = {}
            if method in ("interpolate", "crossover"):
                label = ("0.4894", "0.5059")[(cycle + int(method == "crossover")) % 2]
                raw = seeds[label][0]
                if cycle % 4 >= 2:
                    # Re-align a relative party permutation to probe a distinct bridge.
                    perm = rng.permutation(8)
                    raw = raw.reshape(P.shape).transpose(perm).ravel()
                    info["donor_permutation"] = perm.tolist()
                donor = align(x, raw)
                info.update(donor=label, donor_overlap_sq=overlap(x, donor))
            y, details = hop(x, method, gain, cycle, rng, seen[method], donor)
            kicked = trace.consider(y, "kick")
            tau = 2e-3 if cycle % 2 == 0 else 8e-3
            trace.log("hop_start", anchor=anchor, anchor_score=sx, temperature=temperature,
                      score=kicked, first_tau=tau, **info, **details)
            z, sz = descend(y, stop, trace, tau)
            delta = sz - sx
            prob = float(np.exp(-max(0., delta) / temperature))
            draw = float(rng.random())
            accepted = draw < prob
            gain = before - trace.best
            data = stats[method]
            data["attempts"] += 1
            data["accepted"] += int(accepted)
            data["uphill"] += int(accepted and delta > RECORD_TOL)
            data["record_hits"] += int(gain > 0.)
            data["non_roundoff_records"] += int(gain > RECORD_TOL)
            data["material_records"] += int(gain >= MATERIAL)
            data["best"] = sz if data["best"] is None else min(sz, data["best"])
            trace.log("hop_end", candidate=sz, delta=delta, accepted=accepted, probability=prob,
                      draw=draw, record_gain=gain, record=trace.best, return_overlap_sq=overlap(x, z))
            trace.log("acceptance", stats=summarize(stats))
            if accepted:
                x, sx, anchor = z, sz, f"trial_{j}"
        trace.log("job_end", initial=initial, best=trace.best, record_method=trace.record_method,
                  stats=summarize(stats))
        if not args.smoke:
            append_outcome(initial, trace, stats)
    except Exception:
        trace.log("job_error", traceback=traceback.format_exc())
        return 1
    return 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=842417)
    parser.add_argument("--seconds", type=float, default=2600)
    parser.add_argument("--hop-seconds", type=float, default=83)
    parser.add_argument("--max-hops", type=int, default=1000)
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    if not (0 < args.hop_seconds <= args.seconds <= 2610 and args.max_hops > 0):
        parser.error("require positive hop/job budgets, with job <= 2610 seconds")
    if args.smoke:
        args.seconds = min(args.seconds, 95)
        args.hop_seconds = min(args.hop_seconds, 8)
        args.max_hops = min(args.max_hops, 10)
    return run(args)


if __name__ == "__main__":
    raise SystemExit(main())

import argparse
import time
import traceback

import numpy as np

from structured_hops import (
    HERE, METHODS, P, ROOT, Trace, align, bundle, gate, load_seed, matrix,
    residuals, rotation, score, smooth, unit,
)
from structured_hops_s2 import haar, overlap, summarize

TRIPLES = tuple(tuple(map(int, t)) for t in
                ("123", "034", "145", "016", "256", "247", "057", "367"))
DIRECTED = ("pair", "frame", "schmidt")
ORDER = DIRECTED + ("interpolate", "crossover", "extra")
TOL = 2e-12


class Session3Trace(Trace):
    def __init__(self, smoke):
        self.start = time.monotonic()
        self.path = HERE / ("s3_smoke.jsonl" if smoke else "session3.jsonl")
        self.output = HERE / ("s3_smoke.npy" if smoke else "best_state.npy")
        self.best = self.trial_best = np.inf
        self.x = self.trial_x = self.record_method = self.trial = None
        self.method = "seed"
        self.path.write_text("", encoding="utf-8")


def target(x, method, visits, rng):
    losses, _ = residuals(x)
    width = max(3e-5, 0.06 * np.ptp(losses))
    choices = []
    for j, (left, right) in enumerate(P.cuts):
        if method not in DIRECTED:
            choices.append((j, None, left, right))
            continue
        for t in TRIPLES:
            inside = sum(i in left for i in t)
            if method == "schmidt" and inside in (0, 3):
                choices.append((j, t, left if inside == 3 else right,
                                right if inside == 3 else left))
            elif method in ("pair", "frame") and inside in (1, 2):
                choices.append((j, t, left if inside == 1 else right,
                                right if inside == 1 else left))
    best = max(losses[j] for j, _, _, _ in choices)
    choices = [v for v in choices if best - losses[v[0]] <= width]
    least = min(visits.get((j, t), 0) for j, t, _, _ in choices)
    fresh = [v for v in choices if visits.get(v[:2], 0) == least]
    j, t, left, right = fresh[int(rng.integers(len(fresh)))]
    visits[j, t] = least + 1
    return left, right, t, len(choices)


def projector(rng, rank):
    v = haar(rng, 4)[:, :rank]
    return v @ v.conj().T


def propose(x, method, turn, visits, rng, donor=None):
    left, right, triple, eligible = target(x, method, visits, rng)
    info = dict(cut=left, other=right, triple=triple, eligible_targets=eligible)
    turn %= 5
    if method in ("pair", "frame"):
        i, = (i for i in triple if i in left)
        controls = [j for j in triple if j in right]
        if method == "pair":
            rng.shuffle(controls)
            n = 1 + int(turn in (1, 3))
            angle = (0.85, 0.83, 1.28, 1.12, 1.6)[turn]
            for j in controls[:n]:
                u = haar(rng, 16) if turn == 4 else rotation(rng, 16, angle)
                x = gate(x, [i, j], u)
            y = x
            info.update(pairs=[[i, j] for j in controls[:n]],
                        operator="haar" if turn == 4 else "rotation", angle=angle)
        else:
            ranks = ((2, 2), (3, 2), (3, 3), (2, 3), (3, 3))[turn]
            sector = np.kron(*(projector(rng, r) for r in ranks))
            if turn % 2:
                sector = np.eye(16) - sector
            u = np.eye(64) + np.kron(haar(rng, 4) - np.eye(4), sector)
            y = gate(x, [i, *controls], u)
            info.update(site=i, controls=controls, control_ranks=ranks, inverted=bool(turn % 2))
    elif method == "interpolate":
        mix = (0.28, 0.57, 0.69, 0.40, 0.81)[turn]
        theta = np.arccos(np.sqrt(overlap(x, donor)))
        if theta <= 1e-7:
            y = (1 - mix) * x + mix * donor
        else:
            y = (np.sin((1 - mix) * theta) * x + np.sin(mix * theta) * donor) / np.sin(theta)
        info.update(mix=mix)
    else:
        m, inv = matrix(x, left)
        u, s, vh = np.linalg.svd(m, full_matrices=False)
        # Sample the outer quarters of the ordered Schmidt spectrum, not arbitrary half spaces.
        width = (32, 48, 56, 40, 64)[turn]
        k = np.r_[rng.choice(P.D // 4, width, replace=False),
                  rng.choice(np.arange(3 * P.D // 4, P.D), width, replace=False)]
        a, b = u[:, k], vh[k]
        if method == "schmidt":
            strength = (0.45, 0.75, 0.90, 1.0, 0.65)[turn]
            angle = (0.60, 0.95, 1.2, 0.75, 1.4)[turn]
            powers = s[k] ** 2
            block = (a * s[k]) @ b
            a = a @ rotation(rng, len(k), angle)
            b = rotation(rng, len(k), angle) @ b
            reset = np.sqrt((1 - strength) * powers + strength * powers.mean())
            y = m - block + (a * reset) @ b
            info.update(rank=len(k), shrinkage=strength, angle=angle)
        else:
            mix = (0.8, 1., 0.9, 1., 0.95)[turn]
            d, _ = matrix(donor, left)
            if turn % 2:
                y = m + mix * (((d - m) @ b.conj().T) @ b)
            else:
                y = m + mix * (a @ (a.conj().T @ (d - m)))
            info.update(rank=len(k), mix=mix, sector="right" if turn % 2 else "left")
        y = y.reshape(P.shape).transpose(inv).ravel()
    return unit(y), info


def descend(y, stop, trace, bridge):
    start = time.monotonic()
    for fraction, tau in ((0.23, 6e-3 if bridge else 2e-3), (0.47, 4e-4),
                          (0.71, 1e-5)):
        y = smooth(y, tau, start + fraction * (stop - start), trace)
    bundle(trace.trial_x, trace.trial_best, stop, trace)
    return trace.trial_x, trace.trial_best


def append_outcome(initial, trace, stats):
    with (HERE / "notebook.md").open("a", encoding="utf-8") as f:
        f.write("\n### Session 3 queued outcome\n\n")
        f.write(f"- **Numerical (engine-scored):** Seed `{initial:.17g}`; "
                f"saved best `{trace.best:.17g}`, source `{trace.record_method}`. "
                "Re-run `job_s3.json` and independently re-score as shown above.\n")
        for name, row in summarize(stats).items():
            rate = row["acceptance_rate"]
            percent = "n/a" if rate is None else f"{rate:.1%}"
            f.write(f"- **Numerical:** `{name}` accepted {row['accepted']}/{row['attempts']} "
                    f"({percent}), {row['uphill']} uphill; {row['record_hits']} strict record-lowering "
                    f"hops ({row['non_roundoff_records']} beyond `{TOL:g}`), best `{row['best']}`. "
                    "Inspect `job_end` or the last `acceptance` in `session3.jsonl`.\n")


def run(args):
    trace = Session3Trace(args.smoke)
    rng = np.random.default_rng(args.seed)
    deadline = trace.start + args.seconds
    labels = ("0.4894", "0.5059")
    stats = {m: dict(attempts=0, accepted=0, uphill=0, record_hits=0,
                     non_roundoff_records=0, best=None) for m in METHODS}
    seen = {m: {} for m in METHODS}
    trace.log("job_start", seed=args.seed, seconds=args.seconds, hop_seconds=args.hop_seconds)
    try:
        shared = HERE.parent / "shared_best.npy"
        sources = [("evo", ROOT / "evo" / "best_state.npy")]
        if shared.is_file():
            sources.append(("shared", shared))
        sources.extend((label, ROOT / "evo" / f"best_state_prev_{label}.npy")
                       for label in labels)
        seeds = {}
        for label, path in sources:
            x = load_seed(path)
            s = score(x)
            seeds[label] = (x, s, label)
            trace.log("seed", name=label, score=s)
        x, _, label = min(seeds.values(), key=lambda state: state[1])
        trace.consider(x, label)
        initial = trace.best
        directed_seed = min((seeds[k] for k in ("shared", "evo") if k in seeds),
                            key=lambda state: state[1])
        chains = {"directed": directed_seed, "bridge": seeds["evo"]}
        for j in range(args.max_hops):
            now = time.monotonic()
            if deadline - now < 0.75 * args.hop_seconds:
                break
            stop = min(now + args.hop_seconds, deadline)
            cycle, arm = divmod(j, len(ORDER))
            method = ORDER[arm] if ORDER[arm] != "extra" else DIRECTED[cycle % 3]
            bridge = method not in DIRECTED
            lane = "bridge" if bridge else "directed"
            trace.trial, trace.method = j, method
            trace.trial_best, trace.trial_x = np.inf, None
            if bridge and arm == 3 and cycle and cycle % 2 == 0:
                chains[lane] = seeds["evo"]
                trace.log("restart", lane=lane, score=chains[lane][1])
            x, sx, anchor = chains[lane]
            before = trace.best
            progress = np.clip((now - trace.start) / args.seconds, 0, 1)
            hot, cold = (0.028, 0.0012) if bridge else (0.035, 0.0018)
            temperature = float(hot * (cold / hot) ** progress)
            donor, bridge_info = None, {}
            if bridge:
                label = labels[(cycle + int(method == "crossover")) % 2]
                raw = seeds[label][0]
                if cycle % 4 >= 2:
                    perm = rng.permutation(8)
                    raw = raw.reshape(P.shape).transpose(perm).ravel()
                    bridge_info["donor_permutation"] = perm.tolist()
                donor = align(x, raw)
                bridge_info.update(donor=label, donor_overlap_sq=overlap(x, donor))
            y, details = propose(x, method, stats[method]["attempts"], seen[method], rng, donor)
            kicked = trace.consider(y, "kick")
            trace.log("hop_start", lane=lane, anchor=anchor, anchor_score=sx,
                      temperature=temperature, score=kicked, kick_overlap_sq=overlap(x, y),
                      **bridge_info, **details)
            z, sz = descend(y, stop, trace, bridge)
            delta = sz - sx
            probability = float(np.exp(-max(0., delta) / temperature))
            draw = float(rng.random())
            accepted = draw < probability
            gain = before - trace.best
            row = stats[method]
            row["attempts"] += 1
            row["accepted"] += int(accepted)
            row["uphill"] += int(accepted and delta > TOL)
            row["record_hits"] += int(gain > 0.)
            row["non_roundoff_records"] += int(gain > TOL)
            row["best"] = sz if row["best"] is None else min(sz, row["best"])
            trace.log("hop_end", lane=lane, candidate=sz, delta=delta, accepted=accepted,
                      probability=probability, draw=draw, record_gain=gain, record=trace.best,
                      return_overlap_sq=overlap(x, z))
            trace.log("acceptance", stats=summarize(stats))
            if accepted:
                chains[lane] = z, sz, f"trial_{j}"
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
    parser.add_argument("--seed", type=int, default=347821)
    parser.add_argument("--seconds", type=float, default=2540)
    parser.add_argument("--hop-seconds", type=float, default=103)
    parser.add_argument("--max-hops", type=int, default=1000)
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    if not (0 < args.hop_seconds <= args.seconds <= 2600 and args.max_hops > 0):
        parser.error("require positive hop/job budgets, with job <= 2600 seconds")
    if args.smoke:
        args.seconds = min(args.seconds, 109)
        args.hop_seconds = min(args.hop_seconds, 8)
        args.max_hops = min(args.max_hops, 12)
    return run(args)


if __name__ == "__main__":
    raise SystemExit(main())

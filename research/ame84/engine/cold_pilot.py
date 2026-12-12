"""Cold-island evaluator for the recurring pilot. Run from research/ame84."""
import argparse
import json
import math
import os
import pathlib
import shutil
import statistics
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

from engine.evo import EVAL_84_S, EVAL_SEED, GATE, HIT_TOL, ROOT, sha


POP = ROOT / "evo" / "cold"
SEEDS = {"graph": "r4s2", "blocks": "r6s2"}
TRIALS = (EVAL_SEED, EVAL_SEED + 1, EVAL_SEED + 2)


def save(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2, allow_nan=False), encoding="utf-8")
    tmp.replace(path)


def prepare(island, tag, rank=0):
    if not tag.isascii() or not tag.replace("-", "").isalnum() or len(tag) > 80:
        raise ValueError("invalid generation tag")
    folder = POP / island / tag
    folder.mkdir(exist_ok=True, parents=True)
    manifest = folder / "parent.json"
    if manifest.exists():
        return json.loads(manifest.read_text())
    # Legacy one-shot scores are not comparable to the three-seed median.
    population = []
    for path in folder.parent.glob("*/result.json"):
        rec = json.loads(path.read_text())
        if rec["status"] == "scored":
            population.append((rec["median"], str(path.parent / "strategy.py")))
    # rank > 0 spreads the candidates of one generation over the best few parents.
    population.sort()
    pick = population[min(rank, len(population) - 1)] if population else None
    parent = pick[1] if pick else str(ROOT / "strategies" / (SEEDS[island] + ".py"))
    candidate = folder / "strategy.py"
    shutil.copyfile(parent, candidate)
    info = {"island": island, "parent": parent, "candidate": str(candidate),
            "parent_median": pick[0] if pick else None}
    save(manifest, info)
    return info


def trial(folder, n, d, seed, budget, gate):
    from engine.runner import load_strategy, run_one
    mod = load_strategy(str(folder / "strategy.py"))
    record = run_one(mod, n, d, seed, budget, folder, "tier-s-cold")
    error = record["final_max_err"]
    if record["status"] != "ok" or (error is not None and not math.isfinite(error)):
        raise RuntimeError(f"invalid trial ({n},{d}) seed {seed}: {record['status']}; error={error}")
    if not gate and error is None:
        raise ValueError(f"no target state returned for seed {seed}")
    save(folder / f"trial-{n}-{d}-{seed}.json", record)
    if not gate and record["hit"]:
        save(folder / f"HIT-{seed}.json", record)


def evaluate(folder):
    cached = folder / "result.json"
    if cached.exists():
        return json.loads(cached.read_text())
    parent = json.loads((folder / "parent.json").read_text())

    def finish(**values):
        save(cached, values)
        return values

    # A baseline is scored unchanged; all other candidates must change the program.
    if folder.name != "baseline" and sha(folder / "strategy.py") == sha(parent["parent"]):
        return finish(status="unchanged")

    def run(n, d, seed, budget, gate=False):
        output = folder / f"trial-{n}-{d}-{seed}.json"
        if not output.exists():
            env = dict(os.environ, OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
                       OMP_NUM_THREADS="1", AME_NO_FALLBACK="1")
            env.pop("AME_INIT", None)
            if gate:
                env["AME_NO_SEED"] = "1"
            else:
                env.pop("AME_NO_SEED", None)
            args = [sys.executable, "-m", "engine.cold_pilot", "trial", str(folder),
                    str(n), str(d), str(seed), str(budget)]
            subprocess.run(args + (["--gate"] if gate else []), cwd=ROOT, env=env,
                           timeout=budget + 90, check=True, stdout=sys.stderr)
        return json.loads(output.read_text())

    for n, d, exists, budget in GATE:
        rec = run(n, d, EVAL_SEED, budget, True)
        if rec["hit"] != exists:
            return finish(status="gate_failed", case=[n, d], error=rec["final_max_err"])
    with ThreadPoolExecutor(max_workers=len(TRIALS)) as pool:
        rows = list(pool.map(lambda seed: run(8, 4, seed, EVAL_84_S), TRIALS))
    errors = [rec["final_max_err"] for rec in rows]
    return finish(status="scored", seeds=TRIALS, errors=errors, median=statistics.median(errors),
                  best=min(errors), candidate_hit=min(errors) < HIT_TOL)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    ops = parser.add_subparsers(dest="op", required=True)
    p = ops.add_parser("prepare")
    p.add_argument("island", choices=SEEDS)
    p.add_argument("tag")
    p.add_argument("--rank", type=int, default=0)
    ops.add_parser("evaluate").add_argument("folder", type=pathlib.Path)
    p = ops.add_parser("trial")
    p.add_argument("folder", type=pathlib.Path)
    for arg in ("n", "d", "seed", "budget"):
        p.add_argument(arg, type=int)
    p.add_argument("--gate", action="store_true")
    a = parser.parse_args()
    if a.op == "trial":
        trial(a.folder, a.n, a.d, a.seed, a.budget, a.gate)
    else:
        out = prepare(a.island, a.tag, a.rank) if a.op == "prepare" else evaluate(a.folder)
        print(json.dumps(out))


if __name__ == "__main__":
    main()

"""Run a strategy file and record its trajectory.

Usage (from the ame84 directory):
  py -m engine.runner strategies/ap_polar.py --n 8 --d 4 --seeds 2 --budget 120
  py -m engine.runner strategies/ap_polar.py --validate --budget 20

A strategy file defines:
  NAME: str
  PARENT: str | None          # strategy it was derived from (lineage)
  IDEA: str                    # one-line description of the idea
  def search(problem, rng, budget_s, log) -> np.ndarray   # returns best state found
`log(metrics_dict)` appends a trajectory point; call it at least every few seconds.
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "4")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "4")
os.environ.setdefault("MKL_NUM_THREADS", "4")

import argparse
import importlib.util
import json
import pathlib
import time

import numpy as np

from engine.core import Problem, VALIDATION, CALIBRATION, INFORMATIONAL

ROOT = pathlib.Path(__file__).resolve().parent.parent
RUNS = ROOT / "runs"
LEADERBOARD = ROOT / "leaderboard.jsonl"
HIT_TOL = 1e-9


def load_strategy(path: str):
    spec = importlib.util.spec_from_file_location(pathlib.Path(path).stem, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for attr in ("NAME", "search"):
        if not hasattr(mod, attr):
            raise SystemExit(f"strategy {path} is missing {attr}")
    return mod


def run_one(mod, n, d, seed, budget, run_dir: pathlib.Path, agent: str):
    problem = Problem(n, d)
    init_err = None
    init_path = os.environ.get("AME_INIT")
    if init_path and not os.environ.get("AME_NO_SEED"):
        try:
            psi0 = np.load(init_path)
            if psi0.shape == problem.shape:
                problem.init_state = psi0 / np.linalg.norm(psi0)
                problem.init_from = init_path
                init_err = problem.metrics(problem.init_state)["max_err"]
        except (OSError, ValueError):
            pass
    rng = np.random.default_rng(seed)
    traj = (run_dir / f"traj_n{n}_d{d}_s{seed}.jsonl").open("w")
    t0 = time.time()

    def log(m: dict):
        rec = {"t": round(time.time() - t0, 3)}
        for k, v in m.items():
            rec[k] = float(v) if isinstance(v, (np.floating, np.integer)) else v
        traj.write(json.dumps(rec) + "\n")
        traj.flush()

    try:
        psi = mod.search(problem, rng, budget, log)
        status = "ok"
    except Exception as exc:  # strategies are agent-written; record and continue
        psi, status = None, f"error: {type(exc).__name__}: {exc}"
    traj.close()
    final = problem.metrics(psi) if psi is not None else {"max_err": None, "mean_err": None}
    if psi is not None:
        np.save(run_dir / f"state_n{n}_d{d}_s{seed}.npy", psi / np.linalg.norm(psi))
    return {
        "run": run_dir.name, "strategy": mod.NAME, "parent": getattr(mod, "PARENT", None),
        "idea": getattr(mod, "IDEA", ""), "agent": agent, "n": n, "d": d, "seed": seed,
        "budget_s": budget, "elapsed_s": round(time.time() - t0, 2), "status": status,
        "final_max_err": final["max_err"], "final_mean_err": final["mean_err"],
        "hit": bool(final["max_err"] is not None and final["max_err"] < HIT_TOL),
        "init_from": problem.init_from, "init_err": init_err,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("strategy")
    ap.add_argument("--n", type=int, default=8)
    ap.add_argument("--d", type=int, default=4)
    ap.add_argument("--seeds", type=int, default=1)
    ap.add_argument("--seed0", type=int, default=0)
    ap.add_argument("--budget", type=float, default=120, help="seconds per seed")
    ap.add_argument("--validate", action="store_true", help="run the known (n,d) validation suite")
    ap.add_argument("--calibrate", action="store_true", help="run the calibration gate (AME(8,5), exists)")
    ap.add_argument("--informational", action="store_true", help="run informational hard cases (AME(4,6))")
    ap.add_argument("--no-seed", action="store_true",
                    help="set AME_NO_SEED=1: strategies must not start from stored/exact solutions (validation rule V)")
    ap.add_argument("--init", help="declared warm start (rule W): path to a state .npy; sets AME_INIT, exposed as problem.init_state")
    ap.add_argument("--agent", default=os.environ.get("AME_AGENT", "human"))
    args = ap.parse_args()
    if args.no_seed:
        os.environ["AME_NO_SEED"] = "1"
    if args.init:
        os.environ["AME_INIT"] = str(pathlib.Path(args.init).resolve())

    mod = load_strategy(args.strategy)
    stamp = time.strftime("%Y%m%d-%H%M%S")
    suffix = ("_validate" if args.validate else "_calibrate" if args.calibrate
              else "_informational" if args.informational else "")
    if args.no_seed:
        suffix += "_noseed"
    run_dir = RUNS / f"{stamp}_{mod.NAME}{suffix}"
    run_dir.mkdir(parents=True, exist_ok=True)
    (run_dir / "strategy.py").write_text(pathlib.Path(args.strategy).read_text(encoding="utf-8"), encoding="utf-8")

    cases = (VALIDATION if args.validate else CALIBRATION if args.calibrate
             else INFORMATIONAL if args.informational else [(args.n, args.d, None)])
    records = []
    for n, d, exists in cases:
        for s in range(args.seed0, args.seed0 + args.seeds):
            rec = run_one(mod, n, d, s, args.budget, run_dir, args.agent)
            rec["validation"] = args.validate
            rec["calibration"] = args.calibrate
            rec["informational"] = args.informational
            rec["no_seed"] = args.no_seed
            if exists is not None:
                rec["expected_exists"] = exists
                rec["validation_ok"] = rec["hit"] == exists
            records.append(rec)
            print(json.dumps(rec), flush=True)
    with LEADERBOARD.open("a", encoding="utf-8") as f:
        for rec in records:
            f.write(json.dumps(rec) + "\n")
    (run_dir / "summary.json").write_text(json.dumps(records, indent=1), encoding="utf-8")
    if not (args.validate or args.calibrate or args.informational) and any(r["hit"] for r in records):
        print("HIT: candidate AME state found; hand to certifier", flush=True)


if __name__ == "__main__":
    main()

"""Baseline landscape scan: many random-start L-BFGS runs in parallel; histogram of local minima.

  py -m analysis.baseline_scan --starts 4000 --procs 14
"""
from __future__ import annotations

import argparse
import json
import pathlib
import time
from multiprocessing import Pool

import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent


def work(seed):
    from engine.core import local_min, random_state
    rng = np.random.default_rng(seed)
    p, psi = local_min(random_state(rng))
    return seed, p, psi


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--starts", type=int, default=4000)
    ap.add_argument("--procs", type=int, default=14)
    ap.add_argument("--seed0", type=int, default=100000)
    a = ap.parse_args()
    from engine.core import TARGET
    t0 = time.time()
    with Pool(a.procs) as pool:
        res = pool.map(work, range(a.seed0, a.seed0 + a.starts), chunksize=8)
    vals = np.array([r[1] for r in res])
    best = min(res, key=lambda r: r[1])
    out = ROOT / "runs" / f"baseline_{time.strftime('%Y%m%d-%H%M%S')}"
    out.mkdir(parents=True, exist_ok=True)
    np.save(out / "best_state.npy", best[2])
    np.save(out / "values.npy", vals)
    rounded = np.round(vals, 9)
    uniq, cnt = np.unique(rounded, return_counts=True)
    summ = {"starts": a.starts, "secs": round(time.time() - t0, 1), "min": float(vals.min()),
            "min_minus_target": float(vals.min() - TARGET), "hit_target_frac": float(np.mean(np.abs(vals - TARGET) < 1e-9)),
            "below_target": int((vals < TARGET - 1e-12).sum()),
            "lowest_distinct": [[float(u), int(c)] for u, c in list(zip(uniq, cnt))[:15]]}
    (out / "summary.json").write_text(json.dumps(summ, indent=1))
    print(json.dumps(summ, indent=1))


if __name__ == "__main__":
    main()

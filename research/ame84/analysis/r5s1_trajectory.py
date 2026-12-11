"""Summarize recorded r5s1 checkpoints and independently recompute saved metrics."""

import hashlib
import itertools
import json
import math
import sys
from pathlib import Path

import numpy as np

from engine.core import Problem


def weight_enumerator(psi, balanced_proxy):
    n, d = psi.ndim, psi.shape[0]
    psi = psi / np.linalg.norm(psi)
    weights = [1.]
    for k in range(1, n//2 + 1):
        if k == n//2:
            scale_sum = math.comb(n, k) + balanced_proxy
        else:
            scale_sum = 0.
            for left in itertools.combinations(range(n), k):
                right = tuple(j for j in range(n) if j not in left)
                m = psi.transpose(left + right).reshape(d**k, -1)
                rho = m @ m.conj().T
                scale_sum += d**k * np.vdot(rho, rho).real
        weights.append(float(scale_sum - sum(math.comb(n-i, k-i) * weight
                                             for i, weight in enumerate(weights))))
    return weights


def summarize(run):
    summary = json.loads((run / "summary.json").read_text())
    output = {"run": run.name, "sha256": hashlib.sha256((run / "strategy.py").read_bytes()).hexdigest()}
    output["cases"] = cases = []
    for rec in summary:
        n, d, seed = (rec[k] for k in ("n", "d", "seed"))
        tag = f"n{n}_d{d}_s{seed}"
        rows = [json.loads(line) for line in (run / f"traj_{tag}.jsonl").read_text().splitlines()]
        logged = [r for r in rows if r.get("max_err") is not None]
        result = {"case": tag, "elapsed": rec["elapsed_s"], "status": rec["status"],
                  "first": logged[0]["max_err"] if logged else None,
                  "max_gap": max(np.diff([0., *(r["t"] for r in logged)]), default=0.),
                  "validation_ok": rec.get("validation_ok"),
                  "hit": rec["hit"]}
        if logged and rec["final_max_err"] is not None:
            last = rows[-1]
            vector = np.load(run / f"state_{tag}.npy")
            errs = Problem(n, d).cut_errors(vector)
            result.update(max_err=float(errs.max()), A4_proxy=float(2 * (errs @ errs)),
                          min_err=float(errs.min()), steps=last.get("steps"),
                          converged=last.get("converged_phase_fits"),
                          best_affine=last.get("affine"))
            assert abs(result["max_err"] - rec["final_max_err"]) < 1e-8
            assert abs(result["A4_proxy"] - last["A4_proxy"]) < 1e-8
            if n == 8 and d == 4:
                result["A0_to_A4"] = weight_enumerator(vector, result["A4_proxy"])
        if not rec["validation"]:
            restarts = {}
            for row in rows:
                restart = row["restart"]
                if row["phase"] == "graph":
                    restarts[restart] = {
                        "time": row["t"],
                        "perfect_graph_cuts": row["rank_deficits"].count(0),
                    }
                if row["phase"] == "restart_end":
                    restarts[restart].update(duration=row["t"] - restarts[restart]["time"],
                                             trials=row["trials"], global_best=row["max_err"],
                                             status=row["status"])
                if row["phase"] in ("phase_lbfgs", "phase_lm", "phase_end"):
                    stats = restarts[restart]
                    stats.setdefault("initial", row["max_err"])
                    if row["max_err"] < stats.get("minimum_logged", float("inf")):
                        stats.update(minimum_logged=row["max_err"], A4_proxy_logged=row["A4_proxy"],
                                     min_logged_at_s=row["t"])
            result["restarts"] = list(restarts.values())
        cases.append(result)
    return output


if __name__ == "__main__":
    for name in sys.argv[1:]:
        print(json.dumps(summarize(Path("runs") / name), indent=2))

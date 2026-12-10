"""How close are we, and should we stop? Applies the stopping rules in DESIGN.md.

  py -m engine.progress
"""
from __future__ import annotations

import json
import pathlib
import re
from collections import defaultdict

import numpy as np

from engine.core import Problem
from engine.similarity import load_claims

ROOT = pathlib.Path(__file__).resolve().parent.parent

# Stopping-rule parameters (edit here; documented in DESIGN.md).
STAGNATION_ROUNDS = 3          # rounds without >= MIN_REL_IMPROVEMENT on best (8,4) max_err
MIN_REL_IMPROVEMENT = 0.10
MIN_FAMILIES = 5               # distinct approach families with >= MIN_RUNS_PER_FAMILY (8,4) runs
MIN_RUNS_PER_FAMILY = 3
BUDGET_TOTAL_CREDITS = None    # set to the user's budget; None = no total cap


def load(path):
    if not path.exists():
        return []
    return [json.loads(x) for x in path.read_text(encoding="utf-8").splitlines() if x.strip()]


def round_of(agent):
    m = re.match(r"r(\d+)s\d+", str(agent or ""))
    return int(m.group(1)) if m else None


def has_err_log(r):
    """False for runs whose trajectory never logged max_err (e.g. exact searches returning a fallback state)."""
    p = ROOT / "runs" / r["run"] / f"traj_n{r['n']}_d{r['d']}_s{r['seed']}.jsonl"
    if not p.exists():
        return True
    for line in p.read_text(encoding="utf-8").splitlines():
        if '"max_err"' in line and '"max_err": null' not in line:
            return True
    return False


def loss_of_state(run, seed, n=8, d=4):
    p = ROOT / "runs" / run / f"state_n{n}_d{d}_s{seed}.npy"
    if not p.exists():
        return None
    e = Problem(n, d).cut_errors(np.load(p))
    return float((e ** 2).sum())


def main():
    import sys
    sys.stdout.reconfigure(encoding="utf-8")
    rows = load(ROOT / "leaderboard.jsonl")
    claims = {c["label"]: c for c in load_claims()}
    rounds_meta = load(ROOT / "notes" / "rounds.jsonl")
    target = [r for r in rows if (r["n"], r["d"]) == (8, 4) and not r.get("validation") and not r.get("calibration")
              and r.get("final_max_err") is not None and has_err_log(r)]
    hits = [r for r in target if r.get("hit")]

    best_by_round = {}
    for r in target:
        k = round_of(r.get("strategy")) or 0
        best_by_round[k] = min(best_by_round.get(k, 9e9), r["final_max_err"])
    cum, history = 9e9, []
    for k in sorted(best_by_round):
        cum = min(cum, best_by_round[k])
        history.append((k, best_by_round[k], cum))
    stagnant, reviewed = 0, []
    for i in range(1, len(history)):
        prev, cur = history[i - 1][2], history[i][2]
        stagnant = stagnant + 1 if cur > prev * (1 - MIN_REL_IMPROVEMENT) else 0
        if (ROOT / "notes" / f"stall_review_r{history[i][0]}.md").exists():
            reviewed.append(history[i][0])
            stagnant = 0  # a completed stall review restarts the count

    fam_runs = defaultdict(list)
    model_runs = defaultdict(list)
    for r in target:
        c = claims.get(r.get("strategy"), {})
        fam_runs[c.get("family", "unregistered")].append(r["final_max_err"])
        model_runs[c.get("model", "claude-opus-5.5 (pre-diversity r1-2)" if (round_of(r.get("strategy")) or 0) <= 2 else "unknown")].append(r["final_max_err"])
    covered = [f for f, v in fam_runs.items() if len(v) >= MIN_RUNS_PER_FAMILY and f != "unregistered"]

    calib = [r for r in rows if (r["n"], r["d"]) == (8, 5) and not r.get("validation")]  # incl. queue runs
    calib_solved = sorted({r["strategy"] for r in calib if r.get("hit")})
    credits = sum(x.get("credits", 0) for x in rounds_meta)

    print("# Progress toward AME(8,4)\n")
    if target:
        best = min(target, key=lambda r: r["final_max_err"])
        L = loss_of_state(best["run"], best["seed"])
        print(f"- Closest state: max_err **{best['final_max_err']:.4g}** (0 = AME; numerical hits reach ~1e-13), "
              f"sum of squared cut errors {L if L is None else round(L, 4)} (0 = AME), from {best['strategy']} ({best['run']}).")
    print(f"- Random state reference: max_err ≈ 1.0. Known-nonexistent AME(8,2) floor ≈ 0.70 (round 1).")
    print(f"- (8,4) runs: {len(target)}; numerical hits: {len(hits)}; credits spent: {credits}"
          f"{'' if BUDGET_TOTAL_CREDITS is None else f' of {BUDGET_TOTAL_CREDITS}'}.\n")
    print("| round | best this round | best so far |\n|---|---|---|")
    for k, b, c in history:
        print(f"| {k} | {b:.4g} | {c:.4g} |")
    print("\n| family | (8,4) runs | best max_err |\n|---|---|---|")
    for f, v in sorted(fam_runs.items(), key=lambda kv: min(kv[1])):
        print(f"| {f} | {len(v)} | {min(v):.4g} |")
    print("\n| searcher model | (8,4) runs | best max_err |\n|---|---|---|")
    for m, v in sorted(model_runs.items(), key=lambda kv: min(kv[1])):
        print(f"| {m} | {len(v)} | {min(v):.4g} |")
    print(f"\nCalibration AME(8,5) solved by: {', '.join(calib_solved) or 'nobody yet'} "
          f"({len(calib)} calibration runs).\n")

    checks = {
        "hit": bool(hits),
        "stagnant": stagnant >= STAGNATION_ROUNDS,
        "coverage": len(covered) >= MIN_FAMILIES,
        "calibrated": bool(calib_solved),
        "budget": BUDGET_TOTAL_CREDITS is not None and credits >= BUDGET_TOTAL_CREDITS,
    }
    print("## Stopping rules\n")
    print(f"- S1 success (numerical hit): {'YES' if checks['hit'] else 'no'}")
    print(f"- S2 stagnation (≥{STAGNATION_ROUNDS} rounds <{int(MIN_REL_IMPROVEMENT*100)}% better): "
          f"{stagnant} round(s) → {'YES' if checks['stagnant'] else 'no'}"
          f"{f' (count reset by stall reviews after rounds {reviewed})' if reviewed else ''}")
    print(f"- S3 coverage (≥{MIN_FAMILIES} families × ≥{MIN_RUNS_PER_FAMILY} runs): {len(covered)} "
          f"({', '.join(covered) or '-'}) → {'YES' if checks['coverage'] else 'no'}")
    print(f"- S4 calibration (a family solves AME(8,5), same 35-cut geometry): {'YES' if checks['calibrated'] else 'no'}")
    print(f"- S5 budget exhausted: {'YES' if checks['budget'] else 'no'}")
    if checks["hit"]:
        rec = "STOP SEARCH → certify the hit (certifier, then Lean step R1.H1); human review before any claim."
    elif checks["budget"]:
        rec = "STOP: budget exhausted. Write up REPORT.md."
    elif checks["stagnant"] and checks["coverage"] and checks["calibrated"]:
        rec = ("PIVOT: calibrated methods across many families all fail → numerical evidence against existence. "
               "Stop searching; switch to a non-existence track (SDP / polynomial certificates) or publish negative results.")
    elif checks["stagnant"]:
        rec = ("PAUSE & REVIEW: best error stuck for "
               f"{stagnant} rounds. Notify the user, do not launch a round, run the stall review "
               "(math approach of each searcher lineage + multi-agent harness), apply improvements, then resume."
               + ("" if checks["calibrated"] else " Calibration AME(8,5) is unsolved, so failures are weakly informative."))
    else:
        rec = "CONTINUE."
    print(f"\n**Recommendation: {rec}**")


if __name__ == "__main__":
    main()




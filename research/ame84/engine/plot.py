"""Plot best (8,4) error vs round -> figures/progress.png (embedded in REPORT.md).

  py -m engine.plot
"""
from __future__ import annotations

import json
import pathlib
from collections import defaultdict

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from engine.core import Problem
from engine.progress import load, round_of
from engine.similarity import load_claims

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "figures" / "progress.png"
NONEXIST_FLOOR_82 = 0.70  # best max_err reached on AME(8,2), which does not exist (round 1)


def sq_err(run, seed, prob):
    p = ROOT / "runs" / run / f"state_n8_d4_s{seed}.npy"
    if not p.exists():
        return None
    return float((prob.cut_errors(np.load(p)) ** 2).sum())


def main():
    rows = [r for r in load(ROOT / "leaderboard.jsonl")
            if (r["n"], r["d"]) == (8, 4) and not r.get("validation") and not r.get("calibration")
            and r.get("final_max_err") is not None]
    claims = {c["label"]: c for c in load_claims()}
    prob = Problem(8, 4)
    by_round = defaultdict(list)
    for r in rows:
        k = round_of(r["strategy"])
        if k is not None:
            fam = claims.get(r["strategy"], {}).get("family", "unregistered")
            by_round[k].append((r["final_max_err"], fam, r))
    rounds = sorted(by_round)
    if not rounds:
        print("no (8,4) runs yet")
        return
    best_round = [min(e for e, _, _ in by_round[k]) for k in rounds]
    cum = list(np.minimum.accumulate(best_round))
    sq_best = []
    for k in rounds:
        vals = [sq_err(r["run"], r["seed"], prob) for _, _, r in by_round[k]]
        vals = [v for v in vals if v is not None]
        sq_best.append(min(vals) if vals else np.nan)

    fams = sorted({f for k in rounds for _, f, _ in by_round[k]})
    colors = dict(zip(fams, plt.cm.tab10.colors))
    fig, (a1, a2) = plt.subplots(1, 2, figsize=(11, 4.2))
    rng = np.random.default_rng(0)
    for k in rounds:
        for e, f, _ in by_round[k]:
            a1.scatter(k + rng.uniform(-0.12, 0.12), e, s=18, color=colors[f], alpha=0.55,
                       label=f if f not in a1.get_legend_handles_labels()[1] else None)
    a1.step(rounds, cum, where="post", color="black", lw=2, label="best so far")
    a1.plot(rounds, best_round, "o", color="black", mfc="white", label="best this round")
    a1.axhline(NONEXIST_FLOOR_82, ls="--", color="grey", lw=1)
    a1.text(rounds[0], NONEXIST_FLOOR_82 + 0.01, "AME(8,2) floor (does not exist)", fontsize=8, color="grey")
    a1.axhline(0, color="green", lw=1)
    a1.text(rounds[0], 0.02, "AME state = 0", fontsize=8, color="green")
    a1.set_xlabel("round")
    a1.set_ylabel("max cut error (worst of 35 cuts)")
    a1.set_title(f"AME(8,4): best max_err = {cum[-1]:.4g}")
    a1.set_xticks(rounds)
    a1.set_ylim(-0.05, max(1.15, max(e for k in rounds for e, _, _ in by_round[k]) + 0.05))
    a1.legend(fontsize=7, loc="upper right")

    a2.plot(rounds, sq_best, "s-", color="tab:purple")
    a2.set_xlabel("round")
    a2.set_ylabel(r"min $\sum_{cuts}$ err$^2$  (≈ $A_4/2$ near 3-uniform)")
    a2.set_title("Residual weight-4 defect (0 = AME)")
    a2.set_xticks(rounds)
    a2.set_ylim(bottom=0)
    fig.tight_layout()
    OUT.parent.mkdir(exist_ok=True)
    fig.savefig(OUT, dpi=130)
    (OUT.with_suffix(".json")).write_text(json.dumps(
        {"rounds": rounds, "best_this_round": best_round, "best_so_far": cum, "min_sq_err": sq_best}, indent=1))
    print(f"wrote {OUT}; best so far {cum[-1]:.6g}")


if __name__ == "__main__":
    main()

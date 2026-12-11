"""Summarize the leaderboard and trajectories for agents and the meta-reviewer.

  py -m engine.report            # markdown summary to stdout
"""
from __future__ import annotations

import json
import pathlib
from collections import defaultdict

ROOT = pathlib.Path(__file__).resolve().parent.parent


def load(path):
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def traj_shape(run, n, d, seed):
    """Coarse trajectory description: error at 10%, 50%, end, and whether it plateaued."""
    pts = load(ROOT / "runs" / run / f"traj_n{n}_d{d}_s{seed}.jsonl")
    pts = [p for p in pts if isinstance(p.get("max_err"), (int, float))]
    if not pts:
        return "no trajectory"
    pick = lambda f: pts[min(len(pts) - 1, int(f * len(pts)))]["max_err"]
    best = min(p["max_err"] for p in pts)
    return f"{len(pts)} pts; err@10%={pick(0.1):.3g} @50%={pick(0.5):.3g} end={pts[-1]['max_err']:.3g} best={best:.3g}"


def main():
    rows = load(ROOT / "leaderboard.jsonl")
    print(f"# AME search report ({len(rows)} runs)\n")
    val = defaultdict(list)
    for r in rows:
        if r.get("validation"):
            val[r["strategy"]].append(r)
    print("## Validation (must pass before (8,4) results are trusted)\n")
    print("| strategy | passed | failing cases |\n|---|---|---|")
    for s, rs in val.items():
        bad = sorted({f"({r['n']},{r['d']})" for r in rs if not r.get("validation_ok")})
        print(f"| {s} | {sum(r.get('validation_ok', False) for r in rs)}/{len(rs)} | {', '.join(bad) or '-'} |")
    print("\n## Target runs, best first\n")
    print("| strategy | parent | agent | n,d | seed | max_err | mean_err | s | trajectory |\n|---|---|---|---|---|---|---|---|---|")
    tgt = [r for r in rows if not r.get("validation") and r.get("final_max_err") is not None]
    for r in sorted(tgt, key=lambda r: r["final_max_err"])[:25]:
        print(f"| {r['strategy']} | {r.get('parent') or '-'} | {r.get('agent')} | {r['n']},{r['d']} | {r['seed']} | "
              f"{r['final_max_err']:.4g} | {r['final_mean_err']:.4g} | {r['elapsed_s']} | {traj_shape(r['run'], r['n'], r['d'], r['seed'])} |")
    errs = [r for r in rows if str(r.get("status", "")).startswith("error")]
    if errs:
        print("\n## Crashed runs\n")
        for r in errs[-10:]:
            print(f"- {r['strategy']} ({r['n']},{r['d']}): {r['status']}")
    hits = [r for r in tgt if r.get("hit") and (r["n"], r["d"]) == (8, 4)]
    print(f"\n## (8,4) numerical hits: {len(hits)}")
    for r in hits:
        print(f"- runs/{r['run']}/state_n8_d4_s{r['seed']}.npy  ({r['strategy']})")


if __name__ == "__main__":
    main()

"""Summarize the leaderboard and trajectories for agents and the meta-reviewer.

  py -m engine.report            # markdown summary to stdout

Validation is keyed on the sha256 of the strategy file snapshot saved by the runner (runs/<run>/strategy.py),
so an (8,4) result is only "trusted" if the exact same file passed every case of the current VALIDATION suite.
Meta-review round 5: a file that differs from a PASS version only in line endings (CRLF vs LF) inherits that PASS
("PASS~<hash>"), and every AME(8,5) run counts as calibration even if it was launched through the long-run queue
without --calibrate (r5s1's queued AME(8,5) hit was otherwise invisible to the calibration table).
Meta-review round 6: (i) "rule-V seed0" column checks rNsM validation seeds against README rule V (seed0 >= 1000*N+100*M;
round 6 agents used 600 because agents/searcher.md said {{ROUND}}00); (ii) (8,4) rows whose strategy snapshot reads
saved states from runs/ are marked "loads runs/" (rule V/W: the (8,4) path then differs from the no-seed validation
path); (iii) a "Rule L" section flags runs whose logged best max_err is far below the engine's final metric or that
logged NaN (r6s2 hash 58d00d8a5b scored unnormalised vectors: logged 0.528, engine 0.6195).
"""
from __future__ import annotations

import hashlib
import json
import math
import re
import pathlib
from collections import defaultdict

from engine.core import VALIDATION

ROOT = pathlib.Path(__file__).resolve().parent.parent
_HASH: dict = {}
_CHASH: dict = {}


def load(path):
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def file_hash(run):
    if run not in _HASH:
        p = ROOT / "runs" / run / "strategy.py"
        _HASH[run] = hashlib.sha256(p.read_bytes()).hexdigest()[:10] if p.exists() else None
    return _HASH[run]


def content_hash(run):
    """Hash with line endings normalised (CRLF -> LF), so an editor re-save does not drop validation."""
    if run not in _CHASH:
        p = ROOT / "runs" / run / "strategy.py"
        _CHASH[run] = (hashlib.sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()[:10]
                       if p.exists() else None)
    return _CHASH[run]


def is_calibration(r):
    return bool(r.get("calibration")) or ((r.get("n"), r.get("d")) == (8, 5) and not r.get("validation"))


def trust_lookup(rows, vstatus):
    """Return f(strategy, run) -> validation status, with line-ending-only variants of a PASS file inheriting it."""
    pass_content = {}
    for r in rows:
        if r.get("validation") and vstatus.get((r["strategy"], file_hash(r["run"]))) == "PASS":
            pass_content[(r["strategy"], content_hash(r["run"]))] = file_hash(r["run"])

    def f(strategy, run):
        st = vstatus.get((strategy, file_hash(run)), "UNVALIDATED")
        if st != "PASS" and (strategy, content_hash(run)) in pass_content:
            return "PASS~" + pass_content[(strategy, content_hash(run))]
        return st
    return f


_RUNS_RE = re.compile(r"""["']runs["']|/ *"runs"|state_n\{?n""")


def loads_saved_states(run):
    """True if the strategy snapshot reads saved states from runs/ (README rule V/W, meta-review round 6)."""
    p = ROOT / "runs" / run / "strategy.py"
    return bool(p.exists() and _RUNS_RE.search(p.read_text(encoding="utf-8", errors="replace")))


def rule_v_seed0(strategy, seeds):
    """README rule V: validation seed0 for agent rNsM must be >= 1000*N + 100*M ('-' for other strategies)."""
    m = re.fullmatch(r"r(\d+)s(\d+)", strategy)
    if not m:
        return "-"
    lo = 1000 * int(m.group(1)) + 100 * int(m.group(2))
    return "ok" if min(seeds) >= lo else f"NO (<{lo})"


def traj_points(run, n, d, seed):
    return load(ROOT / "runs" / run / f"traj_n{n}_d{d}_s{seed}.jsonl")


def first_err(run, n, d, seed):
    """First numeric max_err in a trajectory (inf if none)."""
    for p in traj_points(run, n, d, seed):
        if isinstance(p.get("max_err"), (int, float)) and math.isfinite(p["max_err"]):
            return p["max_err"]
    return float("inf")


def has_err_log(run, n, d, seed):
    return first_err(run, n, d, seed) != float("inf")


def traj_shape(run, n, d, seed):
    """Coarse trajectory description: error at 10%, 50%, end, best, restarts, and when the best was reached."""
    raw = traj_points(run, n, d, seed)
    pts = [p for p in raw if isinstance(p.get("max_err"), (int, float)) and math.isfinite(p["max_err"])]
    restarts = len({p.get("restart") for p in raw if "restart" in p})
    rs = f"; restarts={restarts}" if restarts else ""
    if not pts:
        return f"no max_err logged ({len(raw)} pts{rs})"
    pick = lambda f: pts[min(len(pts) - 1, int(f * len(pts)))]["max_err"]
    ib = min(range(len(pts)), key=lambda i: pts[i]["max_err"])
    t_end = pts[-1].get("t") or 0
    t_best = pts[ib].get("t")
    when = f" @t={t_best:.0f}/{t_end:.0f}s" if isinstance(t_best, (int, float)) and t_end else ""
    return (f"{len(pts)} pts; err@10%={pick(0.1):.3g} @50%={pick(0.5):.3g} end={pts[-1]['max_err']:.3g} "
            f"best={pts[ib]['max_err']:.3g}{when}{rs}")


def validation_table(rows):
    """Return {(strategy, hash): status} and print the per-file-version validation table."""
    need = {(n, d) for n, d, _ in VALIDATION}
    groups = defaultdict(list)
    for r in rows:
        if r.get("validation"):
            groups[(r["strategy"], file_hash(r["run"]))].append(r)
    status = {}
    print("## Validation per strategy file version (sha256 of runs/<run>/strategy.py)\n")
    print(f"Current suite: {', '.join(f'({n},{d}){'+' if e else '-'}' for n, d, e in VALIDATION)}\n")
    print("'solved@1st pt' (meta-review round 4) = positive cases whose FIRST logged max_err is already < 1e-9, i.e.\n"
          "solved by a seed/initializer before any search step; a high count means validation tested the seed\n"
          "generator, not the method run on (8,4) (README rule 11). Fine for exact/algebraic solvers, suspect otherwise.\n")
    print("| strategy | file hash | status | ok/total | failing | missing cases | seeds | fresh seeds | rule-V seed0 | solved@1st pt | runs |\n|---|---|---|---|---|---|---|---|---|---|---|")
    # Seeds used by OTHER file versions of the same strategy (any run kind): a PASS whose seeds are all in
    # this set was obtained on tuning seeds, violating README rule 1 (added by meta-review round 3).
    used_by = defaultdict(set)
    for r in rows:
        used_by[(r["strategy"], file_hash(r["run"]))].add(r.get("seed"))
    for (s, h), rs in groups.items():
        other = set().union(*[v for (s2, h2), v in used_by.items() if s2 == s and h2 != h])
        fresh = "yes" if any(r["seed"] not in other for r in rs) else "NO"
        bad = sorted({(r["n"], r["d"]) for r in rs if not r.get("validation_ok")})
        missing = sorted(need - {(r["n"], r["d"]) for r in rs})
        st = "FAIL" if bad else ("INCOMPLETE" if missing else "PASS")
        status[(s, h)] = st
        seeds = sorted({r["seed"] for r in rs})
        pos = [r for r in rs if r.get("expected_exists")]
        at_start = sum(first_err(r["run"], r["n"], r["d"], r["seed"]) < 1e-9 for r in pos)
        print(f"| {s} | {h} | {st} | {sum(bool(r.get('validation_ok')) for r in rs)}/{len(rs)} | "
              f"{', '.join(map(str, bad)) or '-'} | {', '.join(map(str, missing)) or '-'} | "
              f"{seeds[0]}..{seeds[-1]} | {fresh} | {rule_v_seed0(s, [x for x in seeds if x is not None])} | {at_start}/{len(pos)} | {', '.join(sorted({r['run'] for r in rs}))} |")
    return status


def main():
    rows = load(ROOT / "leaderboard.jsonl")
    print(f"# AME search report ({len(rows)} runs)\n")
    vstatus = validation_table(rows)
    trust = trust_lookup(rows, vstatus)

    tgt = [r for r in rows if not r.get("validation") and r.get("final_max_err") is not None]
    t84 = [r for r in tgt if (r["n"], r["d"]) == (8, 4)]
    print("\n## (8,4) runs, best first (trusted = same file hash has PASS on the current suite)\n")
    print("| strategy | hash | trusted | parent | agent | seed | max_err | mean_err | s | trajectory |\n"
          "|---|---|---|---|---|---|---|---|---|---|")
    for r in sorted(t84, key=lambda r: r["final_max_err"]):
        h = file_hash(r["run"])
        st = trust(r["strategy"], r["run"])
        print(f"| {r['strategy']} | {h} | {'yes' if st.startswith('PASS') else 'no (' + st + ')'}"
              f"{' (' + st + ')' if st.startswith('PASS~') else ''}"
              f"{', loads runs/' if loads_saved_states(r['run']) else ''} | {r.get('parent') or '-'} | "
              f"{r.get('agent')} | {r['seed']} | {r['final_max_err']:.4g} | {r['final_mean_err']:.4g} | "
              f"{r['elapsed_s']} | {traj_shape(r['run'], 8, 4, r['seed'])} |")

    print("\n## Best (8,4) max_err per lineage root\n")
    parent = {r["strategy"]: r.get("parent") for r in rows}

    def root(s):
        seen = set()
        while parent.get(s) and s not in seen:
            seen.add(s)
            s = parent[s]
        return s

    # Runs whose trajectory never logged a numeric max_err (README rule 7) return an unmeasured fallback state
    # (e.g. r4s1's random vector when no candidate support existed); they are listed separately, not ranked.
    best, unlogged = {}, defaultdict(int)
    for r in t84:
        k = r["strategy"]
        if not has_err_log(r["run"], 8, 4, r["seed"]):
            unlogged[k] += 1
            continue
        best[k] = min(best.get(k, 9.9), r["final_max_err"])
    for k, v in sorted(best.items(), key=lambda kv: kv[1]):
        print(f"- {k} (root {root(k)}): {v:.4g}")
    if not best:
        print("- none")
    for k, c in sorted(unlogged.items()):
        if k not in best:
            print(f"- {k} (root {root(k)}): excluded ({c} run(s) with no max_err logged; returned state is a fallback)")

    print("\n## Other target runs (diagnostics on smaller (n,d)), best first, top 15\n")
    print("| strategy | agent | n,d | seed | max_err | s | trajectory |\n|---|---|---|---|---|---|---|")
    other = [r for r in tgt if (r["n"], r["d"]) != (8, 4) and not is_calibration(r)]
    for r in sorted(other, key=lambda r: r["final_max_err"])[:15]:
        print(f"| {r['strategy']} | {r.get('agent')} | {r['n']},{r['d']} | {r['seed']} | {r['final_max_err']:.4g} | "
              f"{r['elapsed_s']} | {traj_shape(r['run'], r['n'], r['d'], r['seed'])} |")

    # Calibration (added by meta-review round 3): results count only for a validated file hash.
    cal = [r for r in tgt if is_calibration(r)]
    print("\n## Calibration runs (hard-but-existing cases), best per strategy file version\n")
    print("| strategy | hash | validated | n,d | runs | best max_err | hit |\n|---|---|---|---|---|---|---|")
    cg = defaultdict(list)
    for r in cal:
        cg[(r["strategy"], file_hash(r["run"]), r["n"], r["d"])].append(r)
    for (s, h, n, d), rs in sorted(cg.items(), key=lambda kv: min(r["final_max_err"] for r in kv[1])):
        st = trust(s, rs[0]["run"])
        print(f"| {s} | {h} | {'yes' if st.startswith('PASS') else 'no (' + st + ')'} | {n},{d} | {len(rs)} | "
              f"{min(r['final_max_err'] for r in rs):.4g} | {any(r.get('hit') for r in rs)} |")
    if not cg:
        print("| - | - | - | - | 0 | - | - |")

    print("\n## Wall-time per agent (sum of elapsed_s; multiply by worker threads for CPU time)\n")
    print("Runner time only; diagnostics outside the runner are not counted here (README rule 3/4).\n")
    print("| agent | total min | validate | (8,4) | calibration | other |\n|---|---|---|---|---|---|")
    wall = defaultdict(lambda: defaultdict(float))
    for r in rows:
        kind = ("validate" if r.get("validation") else "calibration" if is_calibration(r)
                else "t84" if (r.get("n"), r.get("d")) == (8, 4) else "other")
        wall[r.get("agent")][kind] += r.get("elapsed_s") or 0
    for a, w in sorted(wall.items(), key=lambda kv: -sum(kv[1].values())):
        print(f"| {a} | {sum(w.values()) / 60:.1f} | {w['validate'] / 60:.1f} | {w['t84'] / 60:.1f} | "
              f"{w['calibration'] / 60:.1f} | {w['other'] / 60:.1f} |")

    # Rule L (meta-review round 6): the logged trajectory must use the engine metric on the returned state.
    print("\n## Rule L: logged best vs engine final metric (non-validation runs; flags only)\n")
    flagged = 0
    for r in tgt:
        raw = traj_points(r["run"], r["n"], r["d"], r["seed"])
        vals = [p.get("max_err") for p in raw if "max_err" in p]
        nan = sum(1 for v in vals if not isinstance(v, (int, float)) or (isinstance(v, float) and math.isnan(v)))
        fin = [v for v in vals if isinstance(v, (int, float)) and math.isfinite(v)]
        low = min(fin) if fin else None
        gap = low is not None and low < r["final_max_err"] - max(0.02, 0.05 * r["final_max_err"])
        if nan or gap:
            flagged += 1
            print(f"- {r['strategy']} [{file_hash(r['run'])}] ({r['n']},{r['d']}) seed {r['seed']}: engine "
                  f"{r['final_max_err']:.4g}, logged best {low if low is None else round(low, 4)}, "
                  f"{nan}/{len(vals)} NaN/non-numeric points")
    if not flagged:
        print("- none")

    errs = [r for r in rows if str(r.get("status", "")).startswith("error")]
    if errs:
        print("\n## Crashed runs\n")
        for r in errs[-10:]:
            print(f"- {r['strategy']} [{file_hash(r['run'])}] ({r['n']},{r['d']}): {r['status']}")
    hits = [r for r in t84 if r.get("hit")]
    print(f"\n## (8,4) numerical hits: {len(hits)}")
    for r in hits:
        h = file_hash(r["run"])
        print(f"- runs/{r['run']}/state_n8_d4_s{r['seed']}.npy  ({r['strategy']}, hash {h}, "
              f"validation {trust(r['strategy'], r['run'])})")


if __name__ == "__main__":
    main()

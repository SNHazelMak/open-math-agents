"""AlphaEvolve/FunSearch-style program evolution for AME(8,4) (no LLM here; the workflow does the mutations).

State lives in evo/: programs/<cid>.py, db.jsonl (one record per candidate, latest wins), evalq/ (pending evals).

  py -m engine.evo init                 # seed islands from validated strategy files
  py -m engine.evo next --n 4           # JSON list of mutation tasks (parent, inspirations, output path)
  py -m engine.evo submit <cid>         # queue a written candidate for evaluation
  py -m engine.evo evalworker --threads 2   # evaluate queued candidates forever (run 4 in parallel)
  py -m engine.evo wait --max-pending 8 # block until the eval backlog is small (workflow backpressure)
  py -m engine.evo status               # islands, best per island, throughput
  py -m engine.evo credits <n>          # record LLM credits spent (orchestrator)

Fitness (lower is better): the gate must pass first (rule V, AME_NO_SEED=1): find AME(4,4) and AME(6,4) to
< 1e-9 and no hit on AME(8,3). Then one (8,4) run of EVAL_84_S seconds; fitness = its best max_err.
Gate failures get fitness = 10 + (gate errors); crashes 99. A (8,4) hit writes notes/HIT_FROM_EVO.txt.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import random
import shutil
import subprocess
import sys
import time
import uuid

ROOT = pathlib.Path(__file__).resolve().parent.parent
EVO = ROOT / "evo"
PROGS, EVALQ, LOCKS, LOGS = EVO / "programs", EVO / "evalq", EVO / "locks", EVO / "logs"
DB = EVO / "db.jsonl"
CREDITS = EVO / "credits.jsonl"
SEEDS = {  # island -> validated seed strategy (stall review r4 / round 6 PASS list)
    "deform": "r6s1", "phasepoly": "r5s3", "halfcut": "r5s1", "nearoa": "r4s3",
}
GATE = [(4, 4, True, 30), (6, 4, True, 45), (8, 3, False, 30)]
EVAL_84_S = 180
EVAL_SEED = 777
MIGRATE_EVERY = 25  # evaluated candidates between migrations
HIT_TOL = 1e-9
# Exploitation islands are warm-started from the shared best (8,4) state (README rule W, problem.init_state);
# exploration islands stay cold so diversity is not lost (FunSearch-style island split).
WARM_ISLANDS = {"deform", "nearoa"}
BEST_STATE = EVO / "best_state.npy"


def _init_dirs():
    for d in (PROGS, EVALQ, LOCKS, LOGS):
        d.mkdir(parents=True, exist_ok=True)


def load_db():
    recs = {}
    if DB.exists():
        for line in DB.read_text(encoding="utf-8").splitlines():
            if line.strip():
                r = json.loads(line)
                recs[r["cid"]] = {**recs.get(r["cid"], {}), **r}
    return recs


def put(rec):
    with DB.open("a", encoding="utf-8") as f:
        f.write(json.dumps(rec) + "\n")


def sha(p):
    """Hash of program text ignoring line endings and the NAME/PARENT/IDEA metadata lines (no-op mutations collide)."""
    lines = pathlib.Path(p).read_text(encoding="utf-8").replace("\r\n", "\n").split("\n")
    body = "\n".join(l for l in lines if not l.startswith(("NAME", "PARENT", "IDEA")) and not l.startswith("# replicate"))
    return hashlib.sha256(body.encode("utf-8")).hexdigest()[:10]


def cmd_init(_a):
    _init_dirs()
    db = load_db()
    for island, name in SEEDS.items():
        cid = f"seed-{island}"
        if cid in db:
            continue
        dst = PROGS / f"{cid}.py"
        shutil.copyfile(ROOT / "strategies" / f"{name}.py", dst)
        put({"cid": cid, "island": island, "parent": None, "source": name, "status": "queued", "created": time.time(),
             "gen": 0})
        (EVALQ / f"{cid}.json").write_text(json.dumps({"cid": cid}), encoding="utf-8")
        print("seeded", cid, "from", name)


def scored(db, island=None):
    out = [r for r in db.values() if r.get("status") == "done" and r.get("fitness") is not None
           and (island is None or r["island"] == island)]
    return sorted(out, key=lambda r: r["fitness"])


def pick_parent(pool, rng):
    # rank-based sampling with temperature: favour good programs, keep diversity
    w = [1.0 / (i + 1) ** 1.2 for i in range(len(pool))]
    return rng.choices(pool, weights=w, k=1)[0]


def cmd_next(a):
    _init_dirs()
    db = load_db()
    rng = random.Random(time.time_ns())
    islands = list(SEEDS)
    counts = {i: sum(1 for r in db.values() if r["island"] == i and r.get("status") in ("pending_write", "queued", "evaluating")) for i in islands}
    tasks = []
    for k in range(a.n):
        island = min(islands, key=lambda i: (counts[i], rng.random()))  # round-robin over least-busy islands
        counts[island] += 1
        pool = scored(db, island)[:8]
        if not pool:
            pool = [db[f"seed-{island}"]] if f"seed-{island}" in db else []
        if not pool:
            continue
        parent = pick_parent(pool, rng)
        others = [r for r in scored(db) if r["island"] != island and r["fitness"] < 10][:6]
        insp = rng.sample(others, k=min(2, len(others)))
        cid = f"c{time.strftime('%m%d%H%M%S')}{uuid.uuid4().hex[:4]}"
        out = PROGS / f"{cid}.py"
        shutil.copyfile(PROGS / f"{parent['cid']}.py", out)
        put({"cid": cid, "island": island, "parent": parent["cid"], "status": "pending_write", "created": time.time(),
             "gen": parent.get("gen", 0) + 1})
        tasks.append({
            "cid": cid, "island": island, "path": str(out),
            "parent": {"cid": parent["cid"], "fitness": parent.get("fitness"), "idea": parent.get("idea", ""),
                       "gate": parent.get("gate"), "traj": parent.get("traj", ""), "notes": parent.get("why", "")},
            "inspirations": [{"cid": r["cid"], "path": str(PROGS / f"{r['cid']}.py"), "fitness": r["fitness"],
                              "idea": r.get("idea", ""), "island": r["island"]} for r in insp],
            "recent_failures": [{"idea": r.get("idea", ""), "fitness": r.get("fitness"), "why": r.get("why", "")}
                                for r in sorted((r for r in db.values() if r["island"] == island and r.get("status") == "done"),
                                                key=lambda r: -r.get("finished", 0))[:4]],
        })
    print(json.dumps(tasks))


def cmd_submit(a):
    _init_dirs()
    db = load_db()
    r = db.get(a.cid)
    if not r:
        sys.exit(f"unknown cid {a.cid}")
    p = PROGS / f"{a.cid}.py"
    idea = ""
    for line in p.read_text(encoding="utf-8").splitlines():
        if line.startswith("IDEA"):
            idea = line.split("=", 1)[1].strip().strip("()\"' ")[:200]
            break
    parent_hash = sha(PROGS / f"{r['parent']}.py") if r.get("parent") else None
    if parent_hash and sha(p) == parent_hash:
        put({"cid": a.cid, "status": "done", "fitness": None, "why": "unchanged from parent", "finished": time.time()})
        print("unchanged; not queued")
        return
    put({"cid": a.cid, "status": "queued", "idea": idea, "hash": sha(p), "submitted": time.time()})
    (EVALQ / f"{a.cid}.json").write_text(json.dumps({"cid": a.cid}), encoding="utf-8")
    print("queued", a.cid)


def _claim():
    for p in sorted(EVALQ.glob("*.json")):
        try:
            fd = os.open(LOCKS / f"{p.name}.lock", os.O_CREAT | os.O_EXCL | os.O_WRONLY)
        except FileExistsError:
            continue
        os.close(fd)
        try:
            cid = json.loads(p.read_text(encoding="utf-8"))["cid"]
            p.unlink()
        except (OSError, json.JSONDecodeError):
            continue
        return cid
    return None


EVAL_SCRIPT = r"""
import json, os, sys, pathlib, time
os.environ["AME_NO_SEED"] = "1"; os.environ["AME_NO_FALLBACK"] = "1"
sys.path.insert(0, %(root)r)
from engine.runner import load_strategy, run_one, LEADERBOARD
mod = load_strategy(%(prog)r)
run_dir = pathlib.Path(%(root)r) / "runs" / (time.strftime("%%Y%%m%%d-%%H%%M%%S") + "_evo_" + %(cid)r)
run_dir.mkdir(parents=True, exist_ok=True)
(run_dir / "strategy.py").write_text(pathlib.Path(%(prog)r).read_text(encoding="utf-8"), encoding="utf-8")
out = {"gate": [], "run": run_dir.name}
ok = True
for n, d, exists, budget in %(gate)r:
    rec = run_one(mod, n, d, %(seed)d, budget, run_dir, "evo:" + %(cid)r)
    rec.update(validation=True, expected_exists=exists, validation_ok=(rec["hit"] == exists), no_seed=True, evo=True)
    out["gate"].append([n, d, rec["final_max_err"], rec["validation_ok"], rec["status"]])
    with open(LEADERBOARD, "a", encoding="utf-8") as f: f.write(json.dumps(rec) + "\n")
    ok = ok and rec["validation_ok"]
    if not ok: break
out["gate_ok"] = ok
if ok:
    os.environ.pop("AME_NO_SEED", None)  # (8,4) may warm-start from saved states (Nexus-style reuse of partial results)
    if %(init)r:
        os.environ["AME_INIT"] = %(init)r  # warm island: declared start = shared best state (rule W)
    rec = run_one(mod, 8, 4, %(seed)d, %(b84)d, run_dir, "evo:" + %(cid)r)
    try:
        import numpy as _np
        from engine.core import Problem as _P
        _e = _P(8, 4).cut_errors(_np.load(run_dir / ("state_n8_d4_s%%d.npy" %% %(seed)d)))
        out["sumsq"] = float((_e ** 2).sum())
    except Exception:
        out["sumsq"] = None
    if rec["final_max_err"] is not None and %(init)r:
        import numpy as np
        bj = pathlib.Path(%(init)r).with_suffix(".json")
        cur = json.loads(bj.read_text())["max_err"] if bj.exists() else 9.0
        if rec["final_max_err"] < cur - 1e-6:
            tmp = pathlib.Path(%(init)r + ".tmp.npy")
            np.save(tmp, np.load(run_dir / ("state_n8_d4_s%%d.npy" %% %(seed)d)))
            os.replace(tmp, %(init)r)
            bj.write_text(json.dumps({"max_err": rec["final_max_err"], "from": run_dir.name, "cid": %(cid)r}))
            out["improved_best"] = True
    rec.update(validation=False, calibration=False, evo=True)
    with open(LEADERBOARD, "a", encoding="utf-8") as f: f.write(json.dumps(rec) + "\n")
    out["e84"] = rec["final_max_err"]; out["hit"] = rec["hit"]; out["status84"] = rec["status"]
print("EVO_RESULT " + json.dumps(out))
"""


def traj_summary(run, seed):
    p = ROOT / "runs" / run / f"traj_n8_d4_s{seed}.jsonl"
    if not p.exists():
        return ""
    pts = [json.loads(x) for x in p.read_text(encoding="utf-8").splitlines() if x.strip()]
    pts = [x for x in pts if isinstance(x.get("max_err"), (int, float))]
    if not pts:
        return "no max_err logged"
    best = min(pts, key=lambda x: x["max_err"])
    q = lambda f: pts[min(len(pts) - 1, int(f * len(pts)))]["max_err"]
    return (f"{len(pts)} pts; start={pts[0]['max_err']:.3g} @25%={q(.25):.3g} @50%={q(.5):.3g} end={pts[-1]['max_err']:.3g} "
            f"best={best['max_err']:.4g} at t={best.get('t', 0):.0f}s; last grad_norm={pts[-1].get('grad_norm')}")


def cmd_evalworker(a):
    _init_dirs()
    env = dict(os.environ, OMP_NUM_THREADS=str(a.threads), OPENBLAS_NUM_THREADS=str(a.threads),
               MKL_NUM_THREADS=str(a.threads))
    print(f"evo eval worker pid {os.getpid()}", flush=True)
    while True:
        cid = _claim()
        if cid is None:
            if a.once:
                return
            time.sleep(10)
            continue
        put({"cid": cid, "status": "evaluating", "eval_started": time.time(), "worker": os.getpid()})
        island = load_db().get(cid, {}).get("island")
        init = str(BEST_STATE) if island in WARM_ISLANDS and BEST_STATE.exists() else ""
        script = EVAL_SCRIPT % {"root": str(ROOT), "prog": str(PROGS / f"{cid}.py"), "cid": cid, "gate": GATE,
                                "seed": EVAL_SEED, "b84": EVAL_84_S, "init": init}
        log = LOGS / f"{cid}.log"
        t0 = time.time()
        try:
            with log.open("w", encoding="utf-8") as fh:
                rc = subprocess.call([sys.executable, "-c", script], cwd=ROOT, env=env, stdout=fh,
                                     stderr=subprocess.STDOUT, timeout=sum(g[3] for g in GATE) + EVAL_84_S + 600)
        except subprocess.TimeoutExpired:
            rc = "timeout"
        res = None
        for line in log.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.startswith("EVO_RESULT "):
                res = json.loads(line[len("EVO_RESULT "):])
        rec = {"cid": cid, "status": "done", "finished": time.time(), "eval_s": round(time.time() - t0, 1), "rc": rc}
        if res is None:
            tail = log.read_text(encoding="utf-8", errors="replace").strip().splitlines()[-3:]
            rec.update(fitness=99.0, why="crash: " + " | ".join(tail)[-300:])
        elif not res["gate_ok"]:
            bad = [g for g in res["gate"] if not g[3]]
            rec.update(fitness=10.0 + sum((g[2] or 1.0) for g in bad), gate=res["gate"], run=res["run"],
                       why=f"gate failed: {bad}")
        else:
            e = res.get("e84")
            ss = res.get("sumsq")
            # tie-break equal max_err by total squared cut error (warm islands often keep the start's max_err)
            fit = (e + 1e-4 * ss) if (e is not None and ss is not None) else e
            rec.update(fitness=fit if fit is not None else 9.0, max_err=e, sumsq=ss, gate=res["gate"], run=res["run"],
                       hit=res.get("hit"),
                       warm=bool(init), improved_best=bool(res.get("improved_best")),
                       traj=traj_summary(res["run"], EVAL_SEED), why="ok" if e is not None else res.get("status84"))
            if res.get("hit"):
                (ROOT / "notes" / "HIT_FROM_EVO.txt").write_text(json.dumps(rec, indent=1), encoding="utf-8")
        put(rec)
        print(f"done {cid} fitness={rec['fitness']} {rec['why'][:80]}", flush=True)
        maybe_migrate()


def maybe_migrate():
    db = load_db()
    done = [r for r in db.values() if r.get("status") == "done"]
    if not done or len(done) % MIGRATE_EVERY:
        return
    best = {i: (scored(db, i) or [None])[0] for i in SEEDS}
    live = {i: b for i, b in best.items() if b}
    for group in (WARM_ISLANDS, set(SEEDS) - WARM_ISLANDS):  # migrate only within warm or within cold islands
        _migrate_within({i: b for i, b in live.items() if i in group})


def _migrate_within(live):
    if len(live) < 2:
        return
    worst = max(live, key=lambda i: live[i]["fitness"])
    champ = min(live.values(), key=lambda r: r["fitness"])
    if champ["island"] == worst:
        return
    cid = f"m{time.strftime('%m%d%H%M%S')}{uuid.uuid4().hex[:4]}"
    shutil.copyfile(PROGS / f"{champ['cid']}.py", PROGS / f"{cid}.py")
    put({"cid": cid, "island": worst, "parent": champ["cid"], "status": "done", "fitness": champ["fitness"],
         "idea": "[migrant] " + champ.get("idea", ""), "why": f"migrated from {champ['island']}", "finished": time.time(),
         "gen": champ.get("gen", 0), "gate": champ.get("gate"), "traj": champ.get("traj")})


def cmd_wait(a):
    while True:
        db = load_db()
        backlog = sum(1 for r in db.values() if r.get("status") in ("queued", "evaluating"))
        if backlog <= a.max_pending:
            print(json.dumps({"backlog": backlog}))
            return
        time.sleep(15)


def cmd_status(_a):
    db = load_db()
    sys.stdout.reconfigure(encoding="utf-8")
    from collections import Counter
    print("statuses:", dict(Counter(r.get("status") for r in db.values())))
    done = [r for r in db.values() if r.get("status") == "done" and r.get("fitness") is not None]
    gate_pass = [r for r in done if r["fitness"] < 10]
    print(f"evaluated {len(done)}; gate passed {len(gate_pass)}; crashes {sum(r['fitness'] >= 99 for r in done)}")
    cr = [json.loads(x) for x in CREDITS.read_text(encoding="utf-8").splitlines()] if CREDITS.exists() else []
    spent = sum(c["credits"] for c in cr)
    muts = sum(1 for r in db.values() if r.get("parent") and not r["cid"].startswith("m"))
    print(f"credits recorded {spent:.0f} over {muts} mutations ({spent / max(1, muts):.1f}/mutation)")
    for i in SEEDS:
        s = scored(db, i)
        best = s[0] if s else None
        print(f"- {i:10s} n={sum(1 for r in db.values() if r['island'] == i):3d} best="
              f"{best['fitness'] if best else None} ({best['cid'] if best else '-'}) {best.get('idea', '')[:70] if best else ''}")
    for r in scored(db)[:5]:
        print(f"  top {r['fitness']:.4g} {r['cid']} [{r['island']}] gen{r.get('gen')} {r.get('idea', '')[:80]}")


def cmd_replicate(a):
    """Re-evaluate an existing program k times (copies with a comment line) to measure fitness noise."""
    _init_dirs()
    db = load_db()
    src = db.get(a.cid)
    if not src:
        sys.exit(f"unknown cid {a.cid}")
    for k in range(a.k):
        cid = f"rep-{a.cid}-{uuid.uuid4().hex[:4]}"
        text = (PROGS / f"{a.cid}.py").read_text(encoding="utf-8")
        (PROGS / f"{cid}.py").write_text(text + f"\n# replicate {k} of {a.cid}\n", encoding="utf-8")
        put({"cid": cid, "island": src["island"], "parent": a.cid, "status": "queued", "replicate_of": a.cid,
             "idea": "[replicate] " + src.get("idea", ""), "created": time.time(), "gen": src.get("gen", 0)})
        (EVALQ / f"{cid}.json").write_text(json.dumps({"cid": cid}), encoding="utf-8")
        print("queued replicate", cid)


def cmd_noise(_a):
    db = load_db()
    groups = {}
    for r in db.values():
        if r.get("replicate_of") and r.get("status") == "done" and r.get("fitness") is not None:
            groups.setdefault(r["replicate_of"], []).append(r["fitness"])
    for cid, vals in groups.items():
        base = db[cid].get("fitness")
        allv = vals + ([base] if base is not None else [])
        print(f"{cid}: n={len(allv)} values={[round(v, 4) for v in allv]} spread={max(allv) - min(allv):.4f}")


def cmd_credits(a):
    with CREDITS.open("a", encoding="utf-8") as f:
        f.write(json.dumps({"t": time.time(), "credits": a.n, "note": a.note}) + "\n")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("init")
    n = sub.add_parser("next"); n.add_argument("--n", type=int, default=4)
    s = sub.add_parser("submit"); s.add_argument("cid")
    w = sub.add_parser("evalworker"); w.add_argument("--threads", type=int, default=2); w.add_argument("--once", action="store_true")
    wt = sub.add_parser("wait"); wt.add_argument("--max-pending", type=int, default=8)
    sub.add_parser("status")
    c = sub.add_parser("credits"); c.add_argument("n", type=float); c.add_argument("--note", default="")
    rp = sub.add_parser("replicate"); rp.add_argument("cid"); rp.add_argument("--k", type=int, default=2)
    sub.add_parser("noise")
    a = ap.parse_args()
    {"init": cmd_init, "next": cmd_next, "submit": cmd_submit, "evalworker": cmd_evalworker, "wait": cmd_wait,
     "status": cmd_status, "credits": cmd_credits, "replicate": cmd_replicate, "noise": cmd_noise}[a.cmd](a)


if __name__ == "__main__":
    main()

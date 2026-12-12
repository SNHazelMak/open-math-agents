"""AlphaEvolve/FunSearch-style program evolution for the two-ququint stabilizer-purity disproof search.
(No LLM here; the `sre-evolve` workflow does the mutations.)  Adapted from research/ame84/engine/evo.py.

State lives in evo/: programs/<cid>.py, db.jsonl (one record per candidate, latest wins), evalq/ (pending evals).

  py -m engine.evo init                  # seed islands from strategies/*.py
  py -m engine.evo next --n 4            # JSON list of mutation tasks
  py -m engine.evo submit <cid>          # queue a written candidate
  py -m engine.evo evalworker            # evaluate queued candidates forever (run several, detached)
  py -m engine.evo wait --max-pending 0  # block until the queue is drained
  py -m engine.evo status
  py -m engine.evo credits <n> --note ..

Program interface: NAME, PARENT, IDEA and `search(rng, budget_s, log) -> list of states` (complex arrays, length 25;
best first).  The evaluator recomputes P itself for every returned state (never trusts the program), so
fitness = min P(returned states) - 49/625 (lower is better; < -1e-12 is a candidate counterexample, which is
re-verified at 60 digits by engine.verify and written to notes/HIT_FROM_EVO.json).
Secondary (logged, used only to break exact ties): n_distinct = number of distinct local-minimum values (rounded 1e-9)
among the returned states, a crude exploration measure; and n_eval = objective evaluations the program reported.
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
SEEDS = {"multistart": "s_multistart", "basin": "s_basin", "balanced": "s_balanced", "ansatz": "s_ansatz"}
EVAL_SEEDS = (101, 202)
EVAL_S = 60          # per seed
HIT_TOL = 1e-12
MIGRATE_EVERY = 16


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
    lines = pathlib.Path(p).read_text(encoding="utf-8").replace("\r\n", "\n").split("\n")
    body = "\n".join(l for l in lines if not l.startswith(("NAME", "PARENT", "IDEA")))
    return hashlib.sha256(body.encode("utf-8")).hexdigest()[:10]


def cmd_init(_a):
    _init_dirs()
    db = load_db()
    for island, name in SEEDS.items():
        cid = f"seed-{island}"
        if cid in db:
            continue
        shutil.copyfile(ROOT / "strategies" / f"{name}.py", PROGS / f"{cid}.py")
        put({"cid": cid, "island": island, "parent": None, "source": name, "status": "queued",
             "created": time.time(), "gen": 0})
        (EVALQ / f"{cid}.json").write_text(json.dumps({"cid": cid}), encoding="utf-8")
        print("seeded", cid)


def key(r):
    # differences below 1e-12 are float noise: quantise so exact ties break on exploration breadth
    return (round(r["fitness"] / 1e-12), -(r.get("n_distinct") or 0))


def scored(db, island=None):
    out = [r for r in db.values() if r.get("status") == "done" and r.get("fitness") is not None
           and (island is None or r["island"] == island)]
    return sorted(out, key=key)


FOCI = [
    "new move type (e.g. symplectic/Clifford-orbit moves, saddle escape along negative-curvature Hessian directions)",
    "objective shaping (deflation from known 49/625 basins, tempered/smoothed objective, continuation in a parameter)",
    "new seed family or structured ansatz (phase polynomials over F_25 or F_5^2, Schmidt parametrisation, code states)",
    "crossover: combine the parent's mechanism with the best idea of an inspiration program",
    "restriction to an invariant subspace of a Clifford subgroup (symmetric ansatz), then release and polish",
    "second-order local analysis: Newton/trust-region on the sphere to classify and escape non-minimal critical points",
    "population method (CMA-ES / differential evolution / particle swarm) on a reduced parametrisation",
    "homotopy between known optimal states (Alltop orbit, product MUB states) searching the path for lower P",
]


def cmd_next(a):
    _init_dirs()
    db = load_db()
    rng = random.Random(time.time_ns())
    islands = list(SEEDS)
    counts = {i: sum(1 for r in db.values() if r["island"] == i and r.get("status") in ("pending_write", "queued", "evaluating"))
              for i in islands}
    foci = rng.sample(FOCI, k=len(FOCI))
    tasks = []
    for k in range(a.n):
        island = min(islands, key=lambda i: (counts[i], rng.random()))
        counts[island] += 1
        pool = [r for r in scored(db, island) if r["fitness"] < 1][:2] or ([db[f"seed-{island}"]] if f"seed-{island}" in db else [])
        if not pool:
            continue
        parent = pool[k % len(pool)]
        others = [r for r in scored(db) if r["island"] != island and r["fitness"] < 1][:6]
        insp = rng.sample(others, k=min(2, len(others)))
        cid = f"c{time.strftime('%m%d%H%M%S')}{uuid.uuid4().hex[:4]}"
        out = PROGS / f"{cid}.py"
        shutil.copyfile(PROGS / f"{parent['cid']}.py", out)
        put({"cid": cid, "island": island, "parent": parent["cid"], "status": "pending_write", "created": time.time(),
             "gen": parent.get("gen", 0) + 1})
        f = lambda r: {"cid": r["cid"], "fitness": r.get("fitness"), "n_distinct": r.get("n_distinct"),
                       "best_values": r.get("best_values"), "idea": r.get("idea", ""), "notes": r.get("why", "")}
        tasks.append({
            "cid": cid, "island": island, "path": str(out), "parent": f(parent), "focus": foci[k % len(foci)],
            "inspirations": [{**f(r), "path": str(PROGS / f"{r['cid']}.py"), "island": r["island"]} for r in insp],
            "recent": [f(r) for r in sorted((r for r in db.values() if r["island"] == island and r.get("status") == "done"),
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
    if r.get("parent") and sha(p) == sha(PROGS / f"{r['parent']}.py"):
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
import json, sys, time, importlib.util, pathlib
import numpy as np
sys.path.insert(0, %(root)r)
from engine.core import purity, local_min, TARGET
spec = importlib.util.spec_from_file_location("cand", %(prog)r)
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
vals, best, best_psi, n_eval = [], 9.0, None, 0
for seed in %(seeds)r:
    t0 = time.time()
    logs = []
    def log(**kw):
        kw["t"] = round(time.time() - t0, 2); logs.append(kw)
    states = mod.search(np.random.default_rng(seed), %(budget)d, log) or []
    el = time.time() - t0
    if el > %(budget)d * 1.5 + 10:
        print("EVO_RESULT " + json.dumps({"error": "overtime %%.0fs" %% el})); sys.exit()
    n_eval += sum(int(l.get("n_eval", 0)) for l in logs[-1:])
    for s in list(states)[:200]:
        s = np.asarray(s, complex).ravel()
        if s.shape != (25,) or not np.all(np.isfinite(s)) or np.linalg.norm(s) < 1e-9:
            continue
        p = purity(s); vals.append(p)
        if p < best:
            best, best_psi = p, s / np.linalg.norm(s)
out = {"best": best, "n_states": len(vals), "n_eval": n_eval,
       "n_distinct": len(set(round(v, 9) for v in vals)),
       "best_values": sorted(set(round(v, 9) for v in vals))[:5]}
if best_psi is not None:
    np.save(%(state)r, best_psi)
print("EVO_RESULT " + json.dumps(out))
"""


def cmd_evalworker(a):
    _init_dirs()
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
    print(f"evo eval worker pid {os.getpid()}", flush=True)
    while True:
        cid = _claim()
        if cid is None:
            if a.once:
                return
            time.sleep(5)
            continue
        put({"cid": cid, "status": "evaluating", "eval_started": time.time(), "worker": os.getpid()})
        state = LOGS / f"{cid}_best.npy"
        script = EVAL_SCRIPT % {"root": str(ROOT), "prog": str(PROGS / f"{cid}.py"), "seeds": list(EVAL_SEEDS),
                                "budget": EVAL_S, "state": str(state)}
        log = LOGS / f"{cid}.log"
        t0 = time.time()
        try:
            with log.open("w", encoding="utf-8") as fh:
                rc = subprocess.call([sys.executable, "-c", script], cwd=ROOT, env=env, stdout=fh,
                                     stderr=subprocess.STDOUT, timeout=len(EVAL_SEEDS) * (EVAL_S * 1.5 + 10) + 120)
        except subprocess.TimeoutExpired:
            rc = "timeout"
        res = None
        for line in log.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.startswith("EVO_RESULT "):
                res = json.loads(line[len("EVO_RESULT "):])
        rec = {"cid": cid, "status": "done", "finished": time.time(), "eval_s": round(time.time() - t0, 1), "rc": rc}
        if res is None or "error" in res:
            tail = log.read_text(encoding="utf-8", errors="replace").strip().splitlines()[-3:]
            rec.update(fitness=99.0, why=("crash: " + " | ".join(tail))[-300:] if res is None else res["error"])
        elif res["n_states"] == 0:
            rec.update(fitness=50.0, why="no valid states returned")
        else:
            from engine.core import TARGET
            fit = res["best"] - TARGET
            rec.update(fitness=fit, best_P=res["best"], n_distinct=res["n_distinct"], n_states=res["n_states"],
                       best_values=res["best_values"], n_eval=res["n_eval"], why="ok")
            if fit < -HIT_TOL:
                import numpy as np
                from engine.verify import verify
                v = verify(np.load(state))
                rec["verify"] = {k: v[k] for k in ("P", "gap", "below_target")}
                (ROOT / "notes" / "HIT_FROM_EVO.json").write_text(json.dumps({**rec, "verify": v}, indent=1),
                                                                    encoding="utf-8")
        put(rec)
        print(f"done {cid} fitness={rec['fitness']:.3e} {rec['why'][:80]}", flush=True)
        maybe_migrate()


def maybe_migrate():
    db = load_db()
    done = [r for r in db.values() if r.get("status") == "done"]
    if not done or len(done) % MIGRATE_EVERY:
        return
    live = {i: b for i in SEEDS if (b := (scored(db, i) or [None])[0])}
    if len(live) < 2:
        return
    worst = max(live, key=lambda i: key(live[i]))
    champ = min(live.values(), key=key)
    if champ["island"] == worst:
        return
    cid = f"m{time.strftime('%m%d%H%M%S')}{uuid.uuid4().hex[:4]}"
    shutil.copyfile(PROGS / f"{champ['cid']}.py", PROGS / f"{cid}.py")
    put({**{k: champ.get(k) for k in ("fitness", "n_distinct", "best_values", "best_P", "gen")},
         "cid": cid, "island": worst, "parent": champ["cid"], "status": "done",
         "idea": "[migrant] " + champ.get("idea", ""), "why": f"migrated from {champ['island']}", "finished": time.time()})


def cmd_wait(a):
    while True:
        db = load_db()
        backlog = sum(1 for r in db.values() if r.get("status") in ("queued", "evaluating"))
        if backlog <= a.max_pending:
            print(json.dumps({"backlog": backlog}))
            return
        time.sleep(10)


def cmd_status(a):
    db = load_db()
    sys.stdout.reconfigure(encoding="utf-8")
    from collections import Counter
    print("statuses:", dict(Counter(r.get("status") for r in db.values())))
    done = [r for r in db.values() if r.get("status") == "done" and r.get("fitness") is not None]
    print(f"evaluated {len(done)}; crashes {sum(r['fitness'] >= 50 for r in done)}; "
          f"hits {sum(r['fitness'] < -HIT_TOL for r in done)}")
    cr = [json.loads(x) for x in CREDITS.read_text(encoding="utf-8").splitlines()] if CREDITS.exists() else []
    print(f"credits recorded {sum(c['credits'] for c in cr):.0f}")
    for i in SEEDS:
        s = scored(db, i)
        b = s[0] if s else None
        print(f"- {i:10s} n={sum(1 for r in db.values() if r['island'] == i):3d} "
              f"best={'%.3e' % b['fitness'] if b else None} nd={b.get('n_distinct') if b else None} "
              f"({b['cid'] if b else '-'}) {b.get('idea', '')[:70] if b else ''}")
    if a.since:
        new = [r for r in done if r.get("finished", 0) >= a.since]
        print(f"since {a.since}: {len(new)} evaluated; min fitness "
              f"{min((r['fitness'] for r in new), default=None)}")
    for r in scored(db)[:6]:
        print(f"  top {r['fitness']:.3e} nd={r.get('n_distinct')} {r['cid']} [{r['island']}] gen{r.get('gen')} "
              f"{r.get('idea', '')[:80]}")


def cmd_credits(a):
    with CREDITS.open("a", encoding="utf-8") as f:
        f.write(json.dumps({"t": time.time(), "credits": a.n, "note": a.note}) + "\n")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("init")
    n = sub.add_parser("next"); n.add_argument("--n", type=int, default=4)
    s = sub.add_parser("submit"); s.add_argument("cid")
    w = sub.add_parser("evalworker"); w.add_argument("--once", action="store_true")
    wt = sub.add_parser("wait"); wt.add_argument("--max-pending", type=int, default=0)
    st = sub.add_parser("status"); st.add_argument("--since", type=float, default=0)
    c = sub.add_parser("credits"); c.add_argument("n", type=float); c.add_argument("--note", default="")
    a = ap.parse_args()
    {"init": cmd_init, "next": cmd_next, "submit": cmd_submit, "evalworker": cmd_evalworker, "wait": cmd_wait,
     "status": cmd_status, "credits": cmd_credits}[a.cmd](a)


if __name__ == "__main__":
    main()

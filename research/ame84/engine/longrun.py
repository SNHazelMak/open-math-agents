"""Long-run job queue: hours-long strategy runs executed by plain Python workers (no LLM credits).

Submit (agents or humans; snapshots the strategy file so later edits don't change the job):
  py -m engine.longrun submit strategies\r4s2.py --seed 7 --hours 1 --by r4s2 --note "A3-pinned restart from 0.5848"
Status:
  py -m engine.longrun status
Worker (the orchestrator keeps a few running in the background):
  py -m engine.longrun work --threads 3

Jobs live in queue/{pending,running,done}/<id>.json; results go to leaderboard.jsonl via engine.runner
with agent "longrun:<by>", so report/progress/plot include them automatically.
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import shutil
import subprocess
import sys
import time
import uuid

ROOT = pathlib.Path(__file__).resolve().parent.parent
Q = ROOT / "queue"
DIRS = {k: Q / k for k in ("pending", "running", "done", "snapshots", "logs")}
MAX_HOURS = 6.0


def _init():
    for d in DIRS.values():
        d.mkdir(parents=True, exist_ok=True)


def submit(args):
    _init()
    src = pathlib.Path(args.strategy)
    if not src.exists():
        sys.exit(f"no such strategy file {src}")
    hours = min(args.hours, MAX_HOURS)
    jid = time.strftime("%Y%m%d-%H%M%S") + "-" + uuid.uuid4().hex[:6]
    snap = DIRS["snapshots"] / f"{jid}_{src.name}"
    shutil.copyfile(src, snap)
    job = {"id": jid, "strategy": str(snap.relative_to(ROOT)), "source": str(src), "n": args.n, "d": args.d,
           "seed": args.seed, "budget_s": int(hours * 3600), "by": args.by, "note": args.note,
           "priority": args.priority, "submitted": time.time(), "status": "pending"}
    (DIRS["pending"] / f"{jid}.json").write_text(json.dumps(job, indent=1), encoding="utf-8")
    print(f"queued {jid}: {src.name} (n={args.n}, d={args.d}, seed={args.seed}, {hours:g} h)")


def status(_args):
    _init()
    for state in ("running", "pending", "done"):
        jobs = sorted((json.loads(p.read_text(encoding="utf-8")) for p in DIRS[state].glob("*.json")),
                      key=lambda j: j["submitted"])
        print(f"## {state} ({len(jobs)})")
        for j in jobs[-15:]:
            extra = f" rc={j.get('rc')} best={j.get('final_max_err')}" if state == "done" else ""
            print(f"- {j['id']} {pathlib.Path(j['source']).name} seed={j['seed']} {j['budget_s']//60} min by={j['by']}"
                  f"{extra} | {j.get('note','')}")


def _claim():
    """Atomically claim the highest-priority pending job (exclusive lock-file creation is atomic on Windows)."""
    locks = Q / "locks"
    locks.mkdir(exist_ok=True)
    jobs = []
    for p in DIRS["pending"].glob("*.json"):
        try:
            jobs.append((-int(json.loads(p.read_text(encoding="utf-8")).get("priority", 0) or 0), p.name, p))
        except (OSError, json.JSONDecodeError, ValueError, TypeError):
            continue
    for _, name, p in sorted(jobs):
        try:
            fd = os.open(locks / f"{name}.lock", os.O_CREAT | os.O_EXCL | os.O_WRONLY)
        except FileExistsError:
            continue
        os.write(fd, str(os.getpid()).encode())
        os.close(fd)
        dst = DIRS["running"] / name
        try:
            os.replace(p, dst)
        except OSError:
            continue
        return dst
    return None


def work(args):
    _init()
    env = dict(os.environ, OMP_NUM_THREADS=str(args.threads), OPENBLAS_NUM_THREADS=str(args.threads),
               MKL_NUM_THREADS=str(args.threads))
    print(f"worker pid {os.getpid()} threads={args.threads}", flush=True)
    while True:
        path = _claim()
        if path is None:
            if args.once:
                return
            time.sleep(30)
            continue
        job = json.loads(path.read_text(encoding="utf-8"))
        job.update(status="running", started=time.time(), worker=os.getpid())
        path.write_text(json.dumps(job, indent=1), encoding="utf-8")
        cmd = [sys.executable, "-m", "engine.runner", job["strategy"], "--n", str(job["n"]), "--d", str(job["d"]),
               "--seeds", "1", "--seed0", str(job["seed"]), "--budget", str(job["budget_s"]),
               "--agent", f"longrun:{job['by']}"]
        log = DIRS["logs"] / f"{job['id']}.log"
        with log.open("w", encoding="utf-8") as fh:
            rc = subprocess.call(cmd, cwd=ROOT, env=env, stdout=fh, stderr=subprocess.STDOUT,
                                 timeout=job["budget_s"] + 1800)
        rec = None
        for line in log.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.startswith("{"):
                try:
                    rec = json.loads(line)
                except json.JSONDecodeError:
                    pass
        job.update(status="done", finished=time.time(), rc=rc, log=str(log.relative_to(ROOT)),
                   run=rec and rec.get("run"), final_max_err=rec and rec.get("final_max_err"),
                   hit=bool(rec and rec.get("hit")))
        (DIRS["done"] / path.name).write_text(json.dumps(job, indent=1), encoding="utf-8")
        path.unlink(missing_ok=True)
        print(f"done {job['id']} rc={rc} max_err={job['final_max_err']} hit={job['hit']}", flush=True)
        if job["hit"] and (job["n"], job["d"]) == (8, 4):
            (ROOT / "notes" / "HIT_FROM_LONGRUN.txt").write_text(json.dumps(job, indent=1), encoding="utf-8")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("submit")
    s.add_argument("strategy")
    s.add_argument("--n", type=int, default=8)
    s.add_argument("--d", type=int, default=4)
    s.add_argument("--seed", type=int, required=True)
    s.add_argument("--hours", type=float, default=1.0)
    s.add_argument("--by", default=os.environ.get("AME_AGENT", "human"))
    s.add_argument("--note", default="")
    s.add_argument("--priority", type=int, default=0)
    sub.add_parser("status")
    w = sub.add_parser("work")
    w.add_argument("--threads", type=int, default=3)
    w.add_argument("--once", action="store_true")
    args = ap.parse_args()
    {"submit": submit, "status": status, "work": work}[args.cmd](args)


if __name__ == "__main__":
    main()

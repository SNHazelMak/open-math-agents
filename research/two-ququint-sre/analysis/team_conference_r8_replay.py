"""Replay the submitted round-8 scripts with bounded single-threaded jobs."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
from uuid import uuid4

ROOT = Path(__file__).resolve().parents[1]
ANALYSIS = ROOT / "analysis"
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUNBUFFERED="1")
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "OMP_THREAD_LIMIT",
            "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
            "BLIS_NUM_THREADS"):
    ENV[var] = "1"


def replay(log, module, *args, cwd=ROOT):
    command = [sys.executable, "-m", f"analysis.team_{module}", *map(str, args)]
    print(f"=== {subprocess.list2cmdline(command[1:])} ===", file=log, flush=True)
    try:
        code = subprocess.run(command, cwd=cwd, env=dict(ENV, PYTHONPATH=str(cwd)),
                              stdout=log, stderr=subprocess.STDOUT, timeout=1150).returncode
    except subprocess.TimeoutExpired:
        code = "timeout"
    print(f"exit={code}\n", file=log, flush=True)
    return code == 0


def run(suite, log):
    if suite == "structural":
        jobs = [("algebraic_r8_exact",), ("sdp_r8_rational",), ("sdp_r8_face",),
                ("sdp_r8_sparse",), ("sdp_r8_galois",), ("sdp_r8_galois", "--assemble")]
        return all([replay(log, *job) for job in jobs])
    if suite == "verify":
        return replay(log, "sdp_r8_verify", ANALYSIS / "team_sdp_r8_candidate.npy")
    scratch = ANALYSIS / f"conference-r8-{uuid4().hex}"
    scratch.mkdir()
    try:
        if suite == "resolve":
            return replay(log, "sdp_r8_resolve", "--candidate", scratch / "candidate.npy")
        isolated = scratch / "analysis"
        isolated.mkdir()
        for path in ANALYSIS.glob("team_analytic_r8_*.py"):
            shutil.copyfile(path, isolated / path.name)
        for name in ("sdpdata.npz", "dual.npz"):
            path = f"team_analytic_r8_{name}"
            shutil.copyfile(ANALYSIS / path, isolated / path)
        shutil.copytree(ROOT / "engine", scratch / "engine", ignore=shutil.ignore_patterns("__pycache__"))
        return all([replay(log, f"analytic_r8_{name}", cwd=scratch)
                    for name in ("build", "solve", "zeroface")])
    finally:
        shutil.rmtree(scratch)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("suite", choices=("structural", "analytic", "resolve", "verify"))
    suite = parser.parse_args().suite
    with (ANALYSIS / f"team_conference_r8_replay_{suite}.out").open("w", encoding="utf-8") as out:
        ok = run(suite, out)
    sys.exit(not ok)

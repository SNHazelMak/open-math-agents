"""Replay all conference-7 computations from the research directory."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
ANALYSIS = ROOT / "analysis"
ENV = dict(os.environ, PYTHONPATH=str(ROOT), PYTHONUNBUFFERED="1",
           PYTHONDONTWRITEBYTECODE="1")
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
            "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    ENV[var] = "1"


def replay(log, module, *args, cwd=ROOT):
    command = [sys.executable, "-m", f"analysis.team_{module}", *map(str, args)]
    print(f"=== {subprocess.list2cmdline(command[1:])} ===", file=log, flush=True)
    try:
        code = subprocess.run(command, cwd=cwd, env=ENV, stdout=log,
                              stderr=subprocess.STDOUT, timeout=1150).returncode
    except subprocess.TimeoutExpired:
        code = "timeout"
    print(f"exit={code}\n", file=log, flush=True)
    return code == 0


def run(suite, log):
    with TemporaryDirectory(prefix="conference-r7-", dir=ANALYSIS) as directory:
        scratch = Path(directory)
        if suite == "lm":
            (scratch / "analysis").mkdir()
            return replay(log, "analytic_r7_lm", cwd=scratch)
        if suite == "analytic":
            return all([replay(log, f"analytic_r7_{name}")
                        for name in ("haar", "hess", "mubrelax", "dps1")])
        candidate = (scratch / "candidate.npy").relative_to(ROOT)
        jobs = [(f"sdp_r7_{name}",) for name in
                ("gram", "counts", "orbits", "bases", "cones", "screen")]
        jobs += [("sdp_r7_affine", "--iterations", 80, "--candidate", candidate),
                 ("sdp_r7_spectrum", "--candidate", candidate),
                 ("sdp_r7_polish", candidate, "--steps", 3)]
        return all([replay(log, *job) for job in jobs])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("suite", choices=("lm", "analytic", "sdp"))
    suite = parser.parse_args().suite
    with (ANALYSIS / f"team_conference_r7_rerun_{suite}.out").open(
            "w", encoding="utf-8") as out:
        ok = run(suite, out)
    sys.exit(not ok)

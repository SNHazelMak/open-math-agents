"""Replay the round-nine evidence from the two-ququint project directory."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
from uuid import uuid4


ROOT = Path(__file__).resolve().parents[1]
ANALYSIS = ROOT / "analysis"
ENV = dict(os.environ, PYTHONPATH=str(ROOT), PYTHONUNBUFFERED="1",
           PYTHONIOENCODING="utf-8", OMP_THREAD_LIMIT="1")
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    ENV[name] = "1"


def replay(log, module, *args, cwd=ROOT):
    command = [sys.executable, "-m", f"analysis.team_{module}", *args]
    print(f"=== {subprocess.list2cmdline(command[1:])} ===", file=log, flush=True)
    try:
        code = subprocess.run(command, cwd=cwd, env=ENV, stdout=log,
                              stderr=subprocess.STDOUT, timeout=1150).returncode
    except subprocess.TimeoutExpired:
        code = 124
    print(f"exit={code}", file=log, flush=True)
    return code == 0


def run(suite, log):
    if suite == "algebraic":
        return all([replay(log, name) for name in ("algebraic_r9_macaulay", "algebraic_r9_orbits")])
    if suite == "colon":
        return replay(log, "analytic_r9_colon33")
    if suite == "analytic":
        checks = [replay(log, name) for name in ("analytic_r9_common", "analytic_r9_colon22",
                                                "analytic_r9_colon44inv")]
        scratch = ANALYSIS / f"conference-r9-{uuid4().hex}"
        (scratch / "analysis").mkdir(parents=True)
        try:
            shutil.copyfile(ANALYSIS / "team_analytic_r7_lmbest.npy",
                            scratch / "analysis" / "team_analytic_r7_lmbest.npy")
            checks += [replay(log, name, cwd=scratch) for name in
                       ("analytic_r9_complexvar", "analytic_r9_complexvar_fromreal")]
        finally:
            shutil.rmtree(scratch)
        return all(checks)
    if suite == "sdp-psd":
        return replay(log, "sdp_r9_psd")
    if suite == "colon-exact":
        return replay(log, "conference_r9_colon_exact")
    scratch = ANALYSIS / f"conference-r9-{uuid4().hex}"
    (scratch / "analysis").mkdir(parents=True)
    try:
        for name in ("team_sdp_r9_eliminate.ps1", "team_sdp_r9_basis.json.gz",
                     "team_sdp_r9_p1033_s3.bin", "team_sdp_r9_p1039_s3.bin",
                     "team_sdp_r8_candidate.npy"):
            shutil.copyfile(ANALYSIS / name, scratch / "analysis" / name)
        checks = [replay(log, "sdp_r9_assemble", cwd=scratch)]
        if not all(checks):
            return False
        if suite == "sdp-rank":
            checks += [replay(log, "sdp_r9_lift", "rank", "--prime", prime,
                              "--strategy", "3", cwd=scratch) for prime in ("1033", "1039")]
            checks.append(replay(log, "sdp_r9_basis", "--replay", cwd=scratch))
        else:
            checks.append(replay(log, "sdp_r9_lift", "adic", "--prime", "1033", "--strategy",
                                 "3", "--digits", "192", "--bits", "85", "--refine", "60",
                                 cwd=scratch))
            if checks[-1]:
                checks.append(replay(log, "sdp_r9_psd", cwd=scratch))
        return all(checks)
    finally:
        shutil.rmtree(scratch)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("suite", choices=("algebraic", "analytic", "colon", "sdp-psd",
                                          "sdp-rank", "sdp-lift", "colon-exact"))
    suite = parser.parse_args().suite
    with (ANALYSIS / f"team_conference_r9_replay_{suite}.out").open("w", encoding="utf-8") as out:
        ok = run(suite, out)
    sys.exit(0 if ok else 1)

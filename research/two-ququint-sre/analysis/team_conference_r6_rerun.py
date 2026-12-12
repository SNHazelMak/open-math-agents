"""Replay the cited round-six experiments, with one computation at a time."""

import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter


def main():
    root = Path(__file__).resolve().parents[1]
    fixture = root / "analysis" / "team_analytic_r6_lperp_best.npy"
    saved = fixture.read_bytes() if fixture.exists() else None
    cases = [
        ("sdp_exact", ()),
        ("analytic_identities", ()),
        ("analytic_perpline", ()),
        ("analytic_invariants", ()),
        ("analytic_wigmoments", ()),
        ("analytic_fakesic", ()),
        ("analytic_localsic", ()),
        ("analytic_zfeas", ()),
        ("sdp_c4", ()),
        ("sdp_c4", ("--minors",)),
        ("sdp_c4", ("--minors", "--flat")),
        ("literature_minima", ()),
        ("analytic_lperp_more", ()),
        ("analytic_lperp_lm", ()),
        ("sdp_amplitude", ()),
    ]
    env = os.environ.copy()
    for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                 "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
        env[name] = "1"
    env["PYTHONUNBUFFERED"] = "1"
    failures = []
    try:
        for case, args in cases:
            team, experiment = case.split("_", 1)
            module = f"analysis.team_{team}_r6_{experiment}"
            print(f"\n=== py -m {module} {' '.join(args)} ===", flush=True)
            start = perf_counter()
            try:
                run = subprocess.run([sys.executable, "-m", module, *args], cwd=root,
                                     env=env, timeout=1140, check=False)
                status = run.returncode
            except subprocess.TimeoutExpired:
                status = "timeout"
            print(f"status={status}; elapsed={perf_counter() - start:.2f}s", flush=True)
            if status != 0:
                failures.append((case, args, status))
    finally:
        if saved is not None:
            fixture.write_bytes(saved)
        else:
            fixture.unlink(missing_ok=True)
    print(f"\nReplay failures: {failures}", flush=True)
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())

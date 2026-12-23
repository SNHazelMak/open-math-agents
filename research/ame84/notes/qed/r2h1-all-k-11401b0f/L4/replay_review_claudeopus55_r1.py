"""Synchronous reproduction of the scripts cited in proof_claudeopus55_r1.md."""

import os
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
REPLAY = HERE / "replay_claudeopus55_r1"
REPLAY.mkdir(exist_ok=True)


def run(stem, args=(), *, name=None, timeout=600, cwd=REPLAY, **settings):
    source = HERE / (stem + "_claudeopus55_r1.py")
    if stem == "l3_lp_flat":
        source = HERE.parent / "L3" / "lp_flat.py"
    cmd = [sys.executable, "-B", "-u", str(source), *map(str, args)]
    env = dict(os.environ, **settings)
    log = REPLAY / ((name or stem) + ".txt")
    with log.open("w", encoding="utf-8") as out:
        print(f"script={source.name}; args={args}; overrides={settings}; wall cap={timeout}s",
              file=out, flush=True)
        try:
            result = subprocess.run(
                cmd, cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT, timeout=timeout
            )
            print(f"\nexit={result.returncode}", file=out)
        except subprocess.TimeoutExpired:
            print("\nUNKNOWN: external wall cap; child terminated", file=out)
    print(log.name, flush=True)


job = sys.argv[1]
if job == "rooted":
    run("verify_rooted", (5,), name="verify_rooted_original", cwd=HERE)
    run("rooted_sat", (5,))
    if (REPLAY / "rooted_model_R5_claudeopus55_r1.npy").is_file():
        run("verify_rooted", (5,), name="verify_rooted_replay")
elif job == "lp":
    run("flat_lp", (1, 4, 0), name="flat_lp_n8", LP_N="8", LP_METHOD="highs-ipm", LP_TIME="90")
    run("flat_lp", (3, 3, 1), name="flat_lp_n8_mind3", LP_N="8", LP_METHOD="highs-ipm", LP_TIME="90")
    for n in (2, 4, 6):
        run("flat_lp", (1, 3, 0), name=f"flat_lp_n{n}", LP_N=str(n), LP_METHOD="highs-ipm", LP_TIME="90")
elif job == "lp-source":
    run("l3_lp_flat", (2, 1, 1, "highs-ipm"), name="l3_lp_flat_n2", timeout=120)
    run("l3_lp_flat", (8, 4, 1, "highs-ipm"), name="l3_lp_flat_highs_ipm", timeout=120)
elif job == "global":
    for solver in ("cadical195", "glucose3"):
        run("global_sat", (2, solver), name="global_sat_" + solver, timeout=300)
elif job == "block":
    run("block_check")
else:
    raise SystemExit(f"unknown replay job: {job}")

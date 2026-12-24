"""Replay the final proof's calculations without replacing the supplied artifacts."""

import argparse
import os
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ENV = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")

CORE = [
    ("check_proof_tables.py",),
    ("check_proof_tables.py", "--emit-graphs"),
    ("check_baseline.py",),
    ("check_negative_controls.py",),
    ("L1/c55r1_certificate15.py",),
    ("L1/c55r1_operators.py",),
    ("L1/c55r1_controls.py",),
    ("L1/c55r1_controls85.py",),
    ("L2/check_dimension_gpt63astra_r1.py",),
    ("L4/witness_barrier_claudeopus55_r1.py",),
    ("L4/two_replica_mixed_claudeopus55_r1.py",),
    ("L4/review_claudeopus55_r1_checks.py",),
]

LEDGER_CHECK = """
from pathlib import Path
import verify_claudeopus55_r1 as v
F, _, _, rows = v.main_84()
lines = ["# family(True=transposed), (a,b,c,m), dim, rank, exact G (strings, entries = 4^8 L), "
         "basis (weight->coef of u_j)"]
lines.extend(map(repr, rows))
assert Path("verify_claudeopus55_r1_blocks.txt").read_text().splitlines() == lines
print("Independent block reconstruction exactly matches the archived ledger.")
v.supplementary_full_span(F)
v.control_local_operators(4)
v.control_states()
"""


def execute(log, title, args, cwd):
    result = subprocess.run(
        [sys.executable, "-B", *args], cwd=cwd, env=ENV, capture_output=True,
        text=True, encoding="utf-8", errors="replace",
    )
    print(f"=== {title} [exit {result.returncode}] ===", file=log)
    print(result.stdout.rstrip(), file=log)
    if result.stderr:
        print(result.stderr.rstrip(), file=log)
    print(file=log, flush=True)
    return result.returncode == 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", action="store_true", help="re-fetch public arXiv inputs")
    args = parser.parse_args()
    with (HERE / "final_review_replay.out").open("w", encoding="utf-8") as log:
        print(sys.version, file=log)
        passed = []
        for script, *cli in CORE:
            path = HERE / script
            assert path.is_file(), script
            passed.append(execute(log, " ".join((script, *cli)), [path.name, *cli], path.parent))
        passed.append(execute(log, "L3 exact ledger, kernels and full spans",
                              ["-c", LEDGER_CHECK], HERE / "L3"))
        print(f"Offline checks: {sum(passed)}/{len(passed)} passed.", file=log, flush=True)
        if args.sources:
            passed.append(execute(log, "Pandya abstract, HTML, PDF and ancillary ZIP",
                                  ["review_checks_claudeopus55_r1.py", "--sources"], HERE / "L2"))
    return 0 if all(passed) else 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    sys.exit(main())

"""Replay the draft 1 computations and the directly relevant historical checks."""
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
ENV = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")


def run(*args):
    result = subprocess.run([sys.executable, "-u", *args], cwd=ROOT, env=ENV, capture_output=True,
                            text=True, check=True)
    if result.stderr:
        print(result.stderr.rstrip())
    return result.stdout.strip()


def compare(stem, mask_times=False):
    out = run(str(Path("analysis") / (stem + ".py")))
    expected = (ROOT / "analysis" / (stem + ".out")).read_text().strip()
    if mask_times:
        out = re.sub(r"\(\d+(?:\.\d+)?s\)", "(<time>)", out)
        expected = re.sub(r"\(\d+(?:\.\d+)?s\)", "(<time>)", expected)
    assert out == expected, (stem, out, expected)
    assert "ALL CHECKS PASSED" in out
    print(f"{stem}: saved output matched" + (" apart from timing" if mask_times else " exactly"))


if __name__ == "__main__":
    for name in ("perm", "overlap"):
        compare(f"aletheia_necessary-conditions_{name}")
    compare("r5s2_nogo_abc", mask_times=True)
    print("r5s4 cubic SDP (numerical):", run(r"analysis\r5s4_sdp.py", "run", "8", "2"))
    print("r6s3 full three-copy level (numerical, targeted ablate calculation):")
    print(run("-c", """from analysis.r6s3_sdp3 import assemble, build_symn_blocks, build_reduced_sdp, solve_reduced
P = assemble(8, 2, mode='minA', use_C3=False)
extra = sum((build_symn_blocks(8, 2, k, P['all_oms'], P['tau'], P['nv']) for k in ('K30', 'K21')), [])
red = build_reduced_sdp(P, extra, use_exact_C3=True)
for solver in ('CLARABEL', 'SCS'):
    result = solve_reduced(red, solver=solver, mode='minA')
    print(solver, result.get('status'), result.get('obj'), result.get('solve_s'))
"""))

"""Replay draft 2 checks without changing the archived proof outputs."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
ANALYSIS = ROOT / "analysis"
PREFIX = "aletheia_necessary-conditions_"
ENV = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
           MKL_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")


def run(*args):
    result = subprocess.run([sys.executable, "-u", *map(str, args)], cwd=ROOT,
                            env=ENV, capture_output=True, text=True,
                            encoding="utf-8", check=True)
    if result.stderr:
        print(result.stderr.rstrip())
    return result.stdout.strip()


def compare(stem, mask_times=False):
    out = run(ANALYSIS / (stem + ".py"))
    expected = (ANALYSIS / (stem + ".out")).read_text(encoding="utf-8").strip()
    if mask_times:
        out = re.sub(r"\(\d+(?:\.\d+)?s\)", "(<time>)", out)
        expected = re.sub(r"\(\d+(?:\.\d+)?s\)", "(<time>)", expected)
    assert out == expected, (stem, out, expected)
    assert "ALL CHECKS PASSED" in out
    print(f"{stem}: saved output matched" + (" apart from timing" if mask_times else " exactly"),
          flush=True)
    if stem == PREFIX + "cutrank":
        assert out.count("min cut rank mod p over 35 cuts = 256;") == 16
        assert "DEFICIENT" not in out
        print("All 16 group/character cases have all 35 full-rank reductions.", flush=True)


def verify_sdp():
    path = ROOT / "certify" / "r6s3_ame84_feasible_cert.json"
    archived = json.loads(path.read_text(encoding="utf-8"))
    # Capture exactly the one intended write in memory; the actual solver and
    # the 50-digit PSD checks run unmodified.
    src = r"""
import json
from pathlib import Path
from analysis import r6s3_sdp3 as module
original = Path.write_text
def capture(self, data, *args, **kwargs):
    if self.resolve() != (module.ROOT / "certify" / "r6s3_ame84_feasible_cert.json").resolve():
        return original(self, data, *args, **kwargs)
    print("CERTIFICATE_JSON", json.dumps(json.loads(data), separators=(",", ":")), flush=True)
    return len(data)
Path.write_text = capture
module.certify_84()
"""
    out = run("-c", src)
    generated = None
    for line in out.splitlines():
        if line.startswith("CERTIFICATE_JSON "):
            generated = json.loads(line.removeprefix("CERTIFICATE_JSON "))
        elif not line.startswith("Saved exact feasibility certificate to"):
            print(line)
    assert generated is not None
    for key in ("exact_rational_hull_checks", "ame84_exact_hull"):
        assert generated[key] == archived[key], key
    print("Exact affine-hull data match the archive; PSD checks are numerical.")


def replay_targeted():
    """Repeat the targeted experiment quoted from review 1."""
    print(run("-c", """
from analysis.r6s3_sdp3 import assemble, build_symn_blocks, build_reduced_sdp, solve_reduced
p = assemble(8, 2, mode="minA", use_C3=False)
extra = sum((build_symn_blocks(8, 2, kind, p["all_oms"], p["tau"], p["nv"])
             for kind in ("K30", "K21")), [])
red = build_reduced_sdp(p, extra, use_exact_C3=True)
for solver in ("CLARABEL", "SCS"):
    result = solve_reduced(red, solver=solver, mode="minA")
    print(solver, result.get("status"), result.get("obj"), result.get("solve_s"))
"""))


if __name__ == "__main__":
    if sys.argv[1:] == ["--sdp"]:
        verify_sdp()
    elif sys.argv[1:] == ["--targeted"]:
        replay_targeted()
    else:
        for name in ("perm", "overlap", "exact", "cutrank"):
            compare(PREFIX + name)
        compare("r5s2_nogo_abc", mask_times=True)
        print("r5s4 cubic SDP (numerical):")
        print(run(ANALYSIS / "r5s4_sdp.py", "minA", "8", "2"))

"""aletheia nogo-index12: re-run r5s2's saved check script unchanged and compare with its archived output.

Records sha256 of analysis/r5s2_nogo_abc.py and strategies/r5s2.py (the engine it imports), runs the script in a
fresh interpreter, saves the new output as analysis/aletheia_nogo-index12_rerun_r5s2.log, and compares every line
with analysis/r5s2_nogo_abc.out after stripping wall-clock timings "(12.3s)".
Run:  py analysis\\aletheia_nogo-index12_rerun_r5s2.py
"""
import hashlib
import pathlib
import re
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
A = ROOT / "analysis"
for p in [A / "r5s2_nogo_abc.py", ROOT / "strategies" / "r5s2.py", A / "r5s2_nogo_abc.out"]:
    print(f"sha256 {p.relative_to(ROOT)} = {hashlib.sha256(p.read_bytes()).hexdigest()}")
t0 = time.time()
res = subprocess.run([sys.executable, str(A / "r5s2_nogo_abc.py")], capture_output=True, text=True, cwd=str(ROOT))
new = res.stdout
(A / "aletheia_nogo-index12_rerun_r5s2.log").write_text(new + res.stderr)
print(f"exit code {res.returncode}, wall {time.time()-t0:.1f}s")
strip = lambda s: [re.sub(r"\(\d+(\.\d+)?s\)", "(_s)", ln).rstrip() for ln in s.strip().splitlines()]
old = strip((A / "r5s2_nogo_abc.out").read_text())
cur = strip(new)
diff = [(i, a, b) for i, (a, b) in enumerate(zip(old, cur)) if a != b]
print(f"lines old={len(old)} new={len(cur)} differing (timings ignored)={len(diff)}")
for i, a, b in diff:
    print(f"  line {i}:\n    old: {a}\n    new: {b}")
ok = res.returncode == 0 and len(old) == len(cur) and not diff and cur[-1].startswith("ALL CHECKS PASSED")
print("RERUN IDENTICAL AND PASSED" if ok else "RERUN MISMATCH")

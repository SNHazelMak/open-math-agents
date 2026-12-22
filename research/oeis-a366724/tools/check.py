"""Check a candidate Lean file for oeis-a366724 steps against the local Lean daemon.

Usage: python tools/check.py <file.lean> [--port 8741]
The file may start with `import OMAReductions.R_oeis_a366724_R1` (the submission form): that import is replaced by
lean/stub_R1.lean (the H3 definition copied verbatim from upstream). `import Mathlib` lines are dropped (the daemon
has Mathlib loaded). Prints rc, messages, and a forbidden-token scan. Falls back to `lake env lean` if the daemon is down.
"""
import json, os, re, subprocess, sys, tempfile, urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FC = r"C:\Users\hazelmak\.oma-shared\formal-conjectures"


def build(path):
    src = open(path, encoding="utf-8").read()
    stub = open(os.path.join(ROOT, "lean", "stub_R1.lean"), encoding="utf-8").read()
    lines = []
    for ln in src.splitlines():
        s = ln.strip()
        if s == "import Mathlib":
            continue
        if s.startswith("import OMAReductions") or s.startswith("import OMAStatements"):
            lines.append(stub)
            continue
        lines.append(ln)
    return src, "\n".join(lines) + "\n"


def main():
    path = sys.argv[1]
    port = 8741
    if "--port" in sys.argv:
        port = int(sys.argv[sys.argv.index("--port") + 1])
    raw, body = build(path)
    bad = [t for t in ("sorry", "native_decide", "axiom ", "admit") if re.search(r"\b" + t.strip() + r"\b", raw)]
    if '"' in raw:
        bad.append("double-quote character")
    try:
        req = urllib.request.Request(f"http://127.0.0.1:{port}/check", data=body.encode("utf-8"), method="POST")
        res = json.loads(urllib.request.urlopen(req, timeout=1800).read())
    except Exception as e:  # daemon down: cold compile
        print(f"(daemon unavailable: {e}; using lake env lean)")
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
            f.write("import Mathlib\n" + body)
        p = subprocess.run(["lake", "env", "lean", f.name], cwd=FC, capture_output=True, text=True, encoding="utf-8")
        res = {"rc": p.returncode, "out": p.stdout + p.stderr}
    print("rc =", res["rc"])
    print(res["out"][-6000:])
    print("forbidden:", bad or "none")
    ok = res["rc"] == 0 and not bad and "sorry" not in res["out"]
    print("RESULT:", "OK" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()

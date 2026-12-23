"""Check a Lean file against the warm Mathlib REPL daemon (tools/lean_daemon.py, port 8738).

Usage: py tools\\lcheck.py <file.lean> [--gate TARGET STUBFILE | --sketch TARGET STUBFILE]
  plain mode : prints rc and Lean messages (the `import` lines are stripped; Mathlib is preloaded).
  gate mode  : additionally requires the skeleton DEFS block verbatim, no forbidden tokens, appends the fidelity
               stub + `#print axioms MO27861Skel.TARGET`, and prints GATE PASS / GATE FAIL <reason>.
Falls back to `lake env lean` (slow, 5-15 min) if the daemon is down.
"""
import json, os, re, subprocess, sys, urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SKEL = os.path.join(ROOT, "lean", "Skeleton.lean")
FC = r"C:\Users\hazelmak\.oma-shared\formal-conjectures"
URL = "http://127.0.0.1:8738/check"
STD = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ["sorry", "admit", "native_decide", "implemented_by", "@[extern", "axiom ", "decide := true",
             "Lean.ofReduceBool", "unsafe "]


def norm(s):
    return s.replace("\r\n", "\n")


def defs_block():
    s = norm(open(SKEL, encoding="utf-8").read())
    return s[s.index("-- BEGIN DEFS"):s.index("-- END DEFS") + len("-- END DEFS")]


PGSK = os.path.join(ROOT, "lean", "pg", "PGroupSketch.lean")


def pgdefs_block():
    s = norm(open(PGSK, encoding="utf-8").read())
    return s[s.index("-- BEGIN PGDEFS"):s.index("-- END PGDEFS") + len("-- END PGDEFS")]


def defs_ok(src, stub):
    """Skeleton DEFS always; the p-group invariants block (PGDEFS) whenever the stub mentions MO27861Skel.PG."""
    if defs_block() not in src:
        return "defs block not verbatim"
    if "MO27861Skel.PG." in stub and pgdefs_block() not in src:
        return "PGDEFS block not verbatim"
    return None


def run(src):
    body = "\n".join(l for l in norm(src).split("\n") if not l.startswith("import "))
    try:
        req = urllib.request.Request(URL, data=body.encode("utf-8"), method="POST")
        with urllib.request.urlopen(req, timeout=1500) as r:
            return json.loads(r.read())
    except Exception as e:
        tmp = os.path.join(ROOT, "lean", "_lcheck_tmp.lean")
        open(tmp, "w", encoding="utf-8").write("import Mathlib\n" + body)
        p = subprocess.run(["lake", "env", "lean", tmp], cwd=FC, capture_output=True, text=True, encoding="utf-8")
        return {"rc": p.returncode, "out": f"(daemon unavailable: {e}; used lake)\n" + p.stdout + p.stderr}


def sketch(src, target, stub):
    """DSP sketch gate: like --gate but `sorry` is allowed (only in leaf lemmas); reports the sorried leaves."""
    e = defs_ok(src, stub)
    if e:
        print("SKETCH FAIL", e); return
    code = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code = "\n".join(l.split("--")[0] for l in code.split("\n"))
    bad = [t for t in FORBIDDEN if t != "sorry" and t in code]
    if bad:
        print("SKETCH FAIL forbidden tokens", bad); return
    r = run(src + "\n\n" + stub + f"\n\n#print axioms MO27861Skel.{target}\n")
    out = r["out"]
    print("rc", r["rc"]); print(out[-6000:])
    if r["rc"] != 0:
        print("SKETCH FAIL compile errors"); return
    lines = [l for l in norm(src).split("\n") if not l.startswith("import ")]
    leaves = []
    for m in re.finditer(r"(?m)^(?:[^\n]*?\.lean:)?(\d+):\d+: warning: declaration uses [`']sorry", out):
        ln = int(m.group(1)) - 1
        while ln >= 0 and not re.match(r"\s*(private |protected )?(theorem|lemma|def|instance|abbrev|noncomputable def)\b", lines[ln] if ln < len(lines) else ""):
            ln -= 1
        leaves.append(lines[ln].strip()[:120] if ln >= 0 else f"line {m.group(1)}")
    m = re.search(r"depends on axioms: \[([^\]]*)\]", out)
    axs = set(a.strip() for a in m.group(1).split(",")) if m else set()
    if not axs <= STD | {"sorryAx"}:
        print("SKETCH FAIL nonstandard axioms", sorted(axs - STD - {"sorryAx"})); return
    print(f"SKETCH PASS sorries={len(leaves)} axioms={sorted(axs)}")
    for l in leaves:
        print("  LEAF", l)


def main():
    src = norm(open(sys.argv[1], encoding="utf-8").read())
    if "--sketch" in sys.argv:
        i = sys.argv.index("--sketch")
        return sketch(src, sys.argv[i + 1], norm(open(sys.argv[i + 2], encoding="utf-8").read()))
    if "--gate" not in sys.argv:
        r = run(src)
        print("rc", r["rc"]); print(r["out"])
        return
    i = sys.argv.index("--gate")
    target, stub = sys.argv[i + 1], norm(open(sys.argv[i + 2], encoding="utf-8").read())
    e = defs_ok(src, stub)
    if e:
        print("GATE FAIL", e); return
    code = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code = "\n".join(l.split("--")[0] for l in code.split("\n"))
    bad = [t for t in FORBIDDEN if t in code]
    if bad:
        print("GATE FAIL forbidden tokens", bad); return
    r = run(src + "\n\n" + stub + f"\n\n#print axioms MO27861Skel.{target}\n")
    out = r["out"]
    print("rc", r["rc"]); print(out[-6000:])
    if r["rc"] != 0:
        print("GATE FAIL compile errors"); return
    if "sorry" in out:
        print("GATE FAIL sorry"); return
    m = re.search(r"depends on axioms: \[([^\]]*)\]", out)
    axs = set(a.strip() for a in m.group(1).split(",")) if m else set()
    if "does not depend on any axioms" not in out and not m:
        print("GATE FAIL no axiom report"); return
    if not axs <= STD:
        print("GATE FAIL nonstandard axioms", sorted(axs - STD)); return
    print("GATE PASS axioms", sorted(axs))


if __name__ == "__main__":
    main()

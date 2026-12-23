"""Check a Lean file against the warm Mathlib REPL daemon (lean_daemon.py on port 8741).

Usage: py check.py <file.lean> [--port 8741]
The file must start with `import Mathlib` (that line is stripped; the daemon has Mathlib preloaded) and may not
import anything else. Prints the Lean messages, then a summary line:
  RESULT rc=<0|1|-1> errors=<n> sorries=<n>
rc 0 means no errors (sorry warnings allowed). Also counts textual `sorry` tokens outside comments.
"""
import json, random, re, sys, time, urllib.request

PORTS = [8741, 8742]
port = None
args = [a for a in sys.argv[1:]]
if "--port" in args:
    i = args.index("--port"); port = int(args[i + 1]); del args[i:i + 2]
if port is None:
    weights = []
    for p in PORTS:
        try:
            weights.append(json.loads(urllib.request.urlopen(f"http://127.0.0.1:{p}/health", timeout=5).read()).get("ready", 0))
        except Exception:
            weights.append(0)
    port = random.choices(PORTS, weights)[0] if sum(weights) else PORTS[0]
src = open(args[0], encoding="utf-8").read()
lines = src.splitlines()
body = "\n".join("" if l.strip() == "import Mathlib" else l for l in lines)
if re.search(r"^\s*import\s", body, re.M):
    print("error: only `import Mathlib` is supported"); print("RESULT rc=1 errors=1 sorries=?"); sys.exit(1)

for attempt in range(60):
    try:
        h = json.loads(urllib.request.urlopen(f"http://127.0.0.1:{port}/health", timeout=10).read())
        if h.get("ready", 0) > 0:
            break
    except Exception:
        pass
    time.sleep(20)
req = urllib.request.Request(f"http://127.0.0.1:{port}/check", data=body.encode("utf-8"), method="POST")
r = json.loads(urllib.request.urlopen(req, timeout=1800).read())
out = r.get("out", "")
print(out)
nerr = len(re.findall(r": error:", out)) + (1 if out.strip().startswith("error") else 0)
nocomment = re.sub(r"/-.*?-/", "", src, flags=re.S)
nocomment = re.sub(r"--.*", "", nocomment)
nsorry = len(re.findall(r"\bsorry\b", nocomment))
print(f"RESULT rc={r.get('rc')} errors={nerr} sorries={nsorry}")
sys.exit(0 if r.get("rc") == 0 else 1)

"""Submission-form gate (local tooling only): compiles FILE exactly as CI does, using the statement olean in
%TEMP%\\mo27861_ci, with `#print axioms OMA.disproof` appended to a copy. Reports bytes, sha256, text checks,
wall time, peak working set, errors and axioms.
Usage: py -X utf8 tools\\gate.py FILE
"""
import hashlib, os, re, subprocess, sys, time, ctypes, ctypes.wintypes as wt

CI = os.path.join(os.environ["TEMP"], "mo27861_ci")
FC = r"C:\Users\hazelmak\.oma-shared\formal-conjectures"
LEAN = r"c:\Users\hazelmak\.elan\toolchains\leanprover--lean4---v4.33.1\bin\lean.exe"
STMT = "theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27861.main) :="


class PMC(ctypes.Structure):
    _fields_ = [("cb", wt.DWORD), ("PageFaultCount", wt.DWORD)] + [(n, ctypes.c_size_t) for n in (
        "PeakWorkingSetSize", "WorkingSetSize", "QuotaPeakPagedPoolUsage", "QuotaPagedPoolUsage",
        "QuotaPeakNonPagedPoolUsage", "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage")]


def peak(pid):
    h = ctypes.windll.kernel32.OpenProcess(0x1000 | 0x0010, False, pid)
    c = PMC()
    c.cb = ctypes.sizeof(c)
    ctypes.windll.psapi.GetProcessMemoryInfo(h, ctypes.byref(c), c.cb)
    ctypes.windll.kernel32.CloseHandle(h)
    return c.PeakWorkingSetSize


def main():
    f = sys.argv[1]
    raw = open(f, "rb").read()
    txt = raw.decode("utf-8")
    print(f"bytes {len(raw)} (cap 524288) {'OK' if len(raw) <= 524288 else 'OVER'}")
    print("sha256", hashlib.sha256(raw).hexdigest())
    print("crlf", b"\r" in raw)
    for bad in ("sorry", "native_decide", "admit", '"'):
        if bad in txt:
            print("FAIL contains", bad)
    print("statement", "OK" if STMT in txt else "FAIL")
    open(os.path.join(CI, "sub_ax.lean"), "w", encoding="utf-8", newline="\n").write(
        txt + "\n#print axioms OMA.disproof\n")
    lp = subprocess.run(["lake", "env", sys.executable, "-c", "import os;print(os.environ['LEAN_PATH'])"], cwd=FC,
                        capture_output=True, text=True).stdout.strip()
    assert "Mathlib" in lp or "mathlib" in lp, lp
    env = dict(os.environ, LEAN_PATH=CI + ";" + lp)
    t0 = time.time()
    # Output goes to a file: polling with an undrained PIPE deadlocks once lean's output fills the pipe buffer.
    op = os.path.join(CI, "out.txt")
    with open(op, "wb") as fo:
        p = subprocess.Popen([LEAN, os.path.join(CI, "sub_ax.lean")], cwd=CI, env=env, stdout=fo, stderr=fo)
        pk = 0
        while p.poll() is None:
            try:
                pk = max(pk, peak(p.pid))
            except Exception:
                pass
            time.sleep(1)
    out, err = open(op, encoding="utf-8", errors="replace").read(), ""
    print(f"exit {p.returncode} in {time.time() - t0:.0f}s, peak WS {pk / 2**30:.2f} GB")
    print("errors:", len(re.findall(r": error", out)))
    print(re.search(r"'OMA\.disproof' depends on axioms: \[[^\]]*\]", out).group(0) if "depends on axioms" in out
          else "NO AXIOMS LINE")
    print("warnings:", len(re.findall(r": warning", out)))


if __name__ == "__main__":
    main()

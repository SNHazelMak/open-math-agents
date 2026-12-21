"""Evolve evaluator for mo-27861 (periodic automorphism towers).

A candidate is a GAP file that assigns a group to CAND (it may define helpers).
We compute the tower CAND, Aut CAND, Aut^2 CAND, ... (DEPTH levels, |Aut| <= CAP,
per-candidate wall-clock TIMEOUT) and score the near-miss

    D = min over levels j < k, k - j >= 2, before any stabilisation, of
        |log2(|A_j| / |A_k|)| + 0.1 * #(mismatched invariants among
        |Z|, |A'|, exponent, nilpotent, A/A', Z invariants, #classes)

with 0.05 for an invariant-identical non-isomorphic pair, and D = 0 iff GAP proves
A_j ~= A_k with minimal period k - j >= 2 (a SOLVE).  Lower is better.

Usage: py eval.py CAND.g [CAND2.g ...] [--depth 8] [--cap 1000000] [--timeout 600]
Prints one JSON object per candidate.
"""
import argparse
import json
import math
import os
import subprocess
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
GAPRT = os.path.join(os.environ["LOCALAPPDATA"], "GAP-4.16.1", "runtime")


def cyg(p):
    p = os.path.abspath(p).replace("\\", "/")
    return "/cygdrive/" + p[0].lower() + p[2:]


def run(cand, depth, cap, timeout):
    tmp = tempfile.mkdtemp(prefix="mo27861_")
    tout = os.path.join(tmp, "tower.txt")
    drv = os.path.join(tmp, "drv.g")
    with open(drv, "w") as f:
        f.write(f'TOUT := "{cyg(tout)}";\nDEPTH := {depth};\nCAP := {cap};\n')
        f.write(f'Read("{cyg(cand)}");\nRead("{cyg(os.path.join(HERE, "tower.g"))}");\n')
    status = "ok"
    # Cygwin re-parents gap.exe, so Windows tree-kill misses it: let coreutils timeout kill it.
    p = subprocess.Popen([os.path.join(GAPRT, "bin", "bash.exe"), "--login", "-c",
                          f"timeout -s KILL {timeout} /opt/gap-4.16.1/gap -q -b -o 16g {cyg(drv)} < /dev/null"],
                         env=dict(os.environ, TERM="xterm"), stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, text=True)
    try:
        out, er = p.communicate(timeout=timeout + 120)
        err = (out + er)[-600:]
        if p.returncode in (124, 137):
            status = "timeout"
    except subprocess.TimeoutExpired:
        subprocess.run(["taskkill", "/F", "/T", "/PID", str(p.pid)], capture_output=True)
        status, err = "timeout", ""
    lines = open(tout).read().splitlines() if os.path.exists(tout) else []
    return status, err, lines


def score(lines):
    lev, iso, end = [], {}, None
    for ln in lines:
        p = ln.split()
        if p[0] == "L":
            lev.append(p[2:])
        elif p[0] == "ISO":
            iso[(int(p[1]), int(p[2]))] = p[3] == "true"
        elif p[0] == "END":
            end = p[1:]
    stable_at = None
    for (j, k), v in iso.items():
        if v and k == j + 1:
            stable_at = j
    best, arg = math.inf, None
    for k in range(len(lev)):
        for j in range(k - 1):
            if stable_at is not None and k > stable_at:
                continue
            if iso.get((j, k)):
                return 0.0, (j, k), lev, end
            a, b = lev[j], lev[k]
            d = abs(math.log2(int(a[0]) / int(b[0])))
            mism = sum(x != y for x, y in zip(a[1:8], b[1:8]))
            d += 0.1 * mism if mism else 0.05
            if d < best:
                best, arg = d, (j, k)
    return best, arg, lev, end


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cands", nargs="+")
    ap.add_argument("--depth", type=int, default=8)
    ap.add_argument("--cap", type=int, default=10**6)
    ap.add_argument("--timeout", type=int, default=600)
    a = ap.parse_args()
    for c in a.cands:
        status, err, lines = run(c, a.depth, a.cap, a.timeout)
        D, pair, lev, end = score(lines)
        out = {"cand": os.path.basename(c), "status": status, "D": None if D == math.inf else round(D, 4),
               "pair": pair, "end": end,
               "tower": [[int(x[0]), int(x[1]), x[8] + "," + x[9]] for x in lev],
               "SOLVE": D == 0.0}
        if not lines or (end is None and status == "ok"):
            out["gap_error"] = err
        print(json.dumps(out), flush=True)


if __name__ == "__main__":
    main()

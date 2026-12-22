"""Run C1_search.g with NW parallel workers for PART (A or B); restartable (finished K's are skipped).

Usage: py C1_launch.py PART NW TIMEOUT
Output: C1_check2_out_<PART>_<k>.txt (one per worker).  PIDs of the bash wrappers are recorded in C1_pids_<PART>.txt.
"""
import glob
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
GAPRT = os.path.join(os.environ["LOCALAPPDATA"], "GAP-4.16.1", "runtime")


def cyg(p):
    p = os.path.abspath(p).replace("\\", "/")
    return "/cygdrive/" + p[0].lower() + p[2:]


part, nw, tmo = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
done = set()
for f in glob.glob(os.path.join(HERE, f"C1_check2_out_{part}_*.txt")):
    for line in open(f):
        p = line.split()
        if p and p[0] == "D":
            done.add((int(p[1]), int(p[2])))
skip = "[" + ",".join(f"[{a},{b}]" for a, b in sorted(done)) + "]"
env = dict(os.environ, TERM="xterm")
procs = []
for k in range(nw):
    out = os.path.join(HERE, f"C1_check2_out_{part}_{k}.txt")
    drv = os.path.join(HERE, f"C1_drv_{part}_{k}.g")
    with open(drv, "w") as fh:
        fh.write(f'PART := "{part}"; WK := {k}; NW := {nw}; OUTF := "{cyg(out)}";\nSKIP := {skip};\n')
        fh.write(f'Read("{cyg(os.path.join(HERE, "C1_search3.g" if part == "B" else "C1_search.g"))}");\n')
    if not os.path.exists(out):
        open(out, "w").close()
    cmd = f"timeout -s KILL {tmo} /opt/gap-4.16.1/gap -q -b -o 8g {cyg(drv)} < /dev/null"
    procs.append(subprocess.Popen([os.path.join(GAPRT, "bin", "bash.exe"), "--login", "-c", cmd], env=env))
with open(os.path.join(HERE, f"C1_pids_{part}.txt"), "a") as fh:
    fh.write(" ".join(str(p.pid) for p in procs) + "\n")
for p in procs:
    p.wait()
print("all workers exited; skipped", len(done))

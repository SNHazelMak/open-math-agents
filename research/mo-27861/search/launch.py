"""Launch parallel GAP Aut-graph workers.

Each worker records its Cygwin PID in out/w_<tag>_<k>.g.pid (exec keeps it = gap's PID).
Stop ONLY recorded workers:  bash --login -c "kill -9 $(cat .../w_<tag>_<k>.g.pid)"

Usage: py launch.py NMIN NMAX WORKERS [LIMIT] [EXCLUDE,...]
Splits all SmallGroups of order NMIN..NMAX (minus excluded orders) into chunks
(<= CHUNK groups each) and distributes them over WORKERS GAP processes.
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "out")
GAPRT = os.path.join(os.environ["LOCALAPPDATA"], "GAP-4.16.1", "runtime")
NRFILE = r"C:\Users\hazelmak\tools\nr.txt"
CHUNK = 400
MODE = os.environ.get("MODE", "ag")  # ag = Aut graph, fm = twisted F_m graph
PREFIX = "fm" if MODE == "fm" else "ag"
SCRIPT = "fmap.g" if MODE == "fm" else "autgraph.g"
MS = os.environ.get("MS", "2,3,4,5,6,8,9,12,16")


def cyg(p):
    p = os.path.abspath(p).replace("\\", "/")
    return "/cygdrive/" + p[0].lower() + p[2:]


nmin, nmax, workers = map(int, sys.argv[1:4])
limit = int(sys.argv[4]) if len(sys.argv) > 4 else 2000
excl = {int(x) for x in sys.argv[5].split(",")} if len(sys.argv) > 5 and sys.argv[5] else set()
nr = [int(x) for x in re.findall(r"\d+", open(NRFILE).read())]
os.makedirs(OUT, exist_ok=True)

chunks = []
for n in range(nmin, nmax + 1):
    if n in excl:
        continue
    c = nr[n - 1]
    for lo in range(1, c + 1, CHUNK):
        hi = min(c, lo + CHUNK - 1)
        if not os.path.exists(os.path.join(OUT, f"{PREFIX}_{n}_{lo}.txt.done")):
            chunks.append((n, lo, hi))

# weight: p-power / smooth orders are costlier; approximate by chunk size * log(n)
chunks.sort(key=lambda t: -(t[2] - t[1] + 1) * t[0].bit_length())
loads = [[0, []] for _ in range(workers)]
for t in chunks:
    w = min(loads, key=lambda x: x[0])
    w[0] += (t[2] - t[1] + 1) * t[0].bit_length()
    w[1].append(t)

env = dict(os.environ, TERM="xterm")
tag = f"{PREFIX}{nmin}_{nmax}"
for k, (_, tasks) in enumerate(loads):
    if not tasks:
        continue
    g = os.path.join(OUT, f"w_{tag}_{k}.g")
    with open(g, "w") as f:
        f.write(f'OUTDIR := "{cyg(OUT)}";\nLIMIT := {limit};\nMS := [{MS}];\n')
        f.write("TASKS := [" + ",".join(f"[{a},{b},{c}]" for a, b, c in tasks) + "];\n")
        f.write(f'Read("{cyg(os.path.join(HERE, SCRIPT))}");\n')
    log = open(os.path.join(OUT, f"w_{tag}_{k}.log"), "w")
    subprocess.Popen(
        [os.path.join(GAPRT, "bin", "bash.exe"), "--login", "-c",
         f"echo $$ > {cyg(g)}.pid; exec /opt/gap-4.16.1/gap -q -b -o 8g {cyg(g)} < /dev/null"],
        env=env, stdout=log, stderr=subprocess.STDOUT,
        creationflags=subprocess.CREATE_NEW_PROCESS_GROUP | subprocess.DETACHED_PROCESS)
    print(f"worker {k}: {len(tasks)} chunks")
print(f"total chunks: {len(chunks)}")

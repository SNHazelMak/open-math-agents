# Driver: run scan_s1.py jobs, at most NPAR at once, writing out_s1_*.txt
# usage: py -X utf8 run_scans.py NPAR
import subprocess, sys, time

def sqfree(n):
    p = 2
    while p * p <= n:
        if n % (p * p) == 0:
            return False
        p += 1
    return True

NPAR = int(sys.argv[1])
jobs = []
for u in [2, 3, 5, 6, 7]:
    jobs.append((u, 1, 10_000_000, 5))
for u in range(2, 25):
    if sqfree(u):
        jobs.append((u, 1, 2_000_000, 7))
for u in range(2, 49):
    if sqfree(u):
        jobs.append((u, 1, 1_000_000, 9))
running = []
while jobs or running:
    while jobs and len(running) < NPAR:
        u, j0, j1, L = jobs.pop(0)
        fn = f'out_s1_L{L}_u{u}_j{j1}.txt'
        f = open(fn, 'w')
        pr = subprocess.Popen([sys.executable, '-X', 'utf8', 'scan_s1.py', str(u), str(j0), str(j1), str(L)],
                              stdout=f, stderr=subprocess.STDOUT)
        running.append((pr, f, fn))
    time.sleep(5)
    still = []
    for pr, f, fn in running:
        if pr.poll() is None:
            still.append((pr, f, fn))
        else:
            f.close()
            print('done', fn, pr.returncode, flush=True)
    running = still
print('ALL DONE', flush=True)

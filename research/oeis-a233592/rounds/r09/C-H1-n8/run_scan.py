import subprocess, math, sys
lo, hi, parts = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
bounds = [lo]
for i in range(1, parts):
    bounds.append(int(math.sqrt(lo*lo+i*(hi*hi-lo*lo)/parts)))
bounds.append(hi+1)
procs = []
for i in range(parts):
    a0, a1 = bounds[i], bounds[i+1]-1
    f = open(f'scan8_{a0}_{a1}.txt', 'w')
    procs.append((subprocess.Popen([sys.executable, '-X', 'utf8', 'scan8.py', str(a0), str(a1)], stdout=f, stderr=subprocess.STDOUT), f, a0, a1))
for p, f, a0, a1 in procs:
    p.wait(); f.close()
    print(a0, a1, open(f'scan8_{a0}_{a1}.txt').read().strip(), flush=True)

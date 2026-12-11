import glob, itertools, time, numpy as np, sys
sys.path.insert(0, 'analysis')
from lib import *
rng = np.random.default_rng(5)
H, _ = hexacode_state()
S3 = [(0, 1, 2), (1, 0, 2), (2, 1, 0), (0, 2, 1), (1, 2, 0), (2, 0, 1)]
sg = None
r2 = np.random.default_rng(7)
for R in [(0, 1, 2, 3)]:
    for _ in range(3): r2.integers(1, 6, 4) if _ < 0 else None
# reuse the exact random sig from a64 (4th test): regenerate identically
r2 = np.random.default_rng(7); sig = tuple(S3[i] for i in r2.integers(1, 6, 4))
X = np.load(glob.glob('runs/*205154*/state_n6_d4_s0.npy')[0]); X /= np.linalg.norm(X)
vals = {}
for name, s in [('hex', H), ('205154s0', X)]:
    v = []
    for p in itertools.permutations(range(6)):
        v.append(round(float(inv3R(s.transpose(p), (0, 1, 2, 3), sig).real * 4096), 3))
    vals[name] = sorted(set(v))
    print(name, 'distinct values of inv over all 720 party relabelings:', vals[name][:12], len(vals[name]), flush=True)
t = time.time(); cnt = 0
for p in itertools.permutations(range(6)):
    if lu_overlap(X, X.transpose(p), rng, restarts=1, iters=60) > 0.999: cnt += 1
print('205154s0: #S6 perms that are LU-symmetries (identity-start):', cnt, '%.1fs' % (time.time() - t))

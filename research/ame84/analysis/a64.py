import glob, itertools, time, numpy as np, sys
sys.path.insert(0, 'analysis')
from lib import *
rng = np.random.default_rng(7)
P6 = Problem(6, 4)
H, G = hexacode_state()
print('hexacode G', G, 'err', P6.metrics(H)['max_err'], flush=True)
phi = np.load(glob.glob('runs/*r1s3_validate/state_n6_d2_s0.npy')[0]); phi /= np.linalg.norm(phi)
Pr = np.einsum('abcdef,ghijkl->agbhcidjekfl', phi, phi).reshape((4,) * 6)
states = {'hexacode': H, 'AME62x2': Pr}
for f in sorted(glob.glob('runs/*r1s3_validate/state_n6_d4_*.npy')):
    states[f.split('\\')[-2][9:15] + f[-6:-4]] = np.load(f) / np.linalg.norm(np.load(f))
for k, s in states.items():
    print(k, 'max_err %.1e' % P6.metrics(s)['max_err'], end='; ')
print(flush=True)
S3 = [(0, 1, 2), (1, 0, 2), (2, 1, 0), (0, 2, 1), (1, 2, 0), (2, 0, 1)]
tests = []
for R in [(0, 1, 2, 3), (0, 1, 2, 4), (1, 2, 4, 5)]:
    tests.append((R, (S3[4], S3[4], S3[4], S3[1])))
    tests.append((R, (S3[4], S3[5], S3[1], S3[2])))
    tests.append((R, (S3[1], S3[2], S3[3], S3[1])))
    tests.append((R, tuple(S3[i] for i in rng.integers(1, 6, 4))))
t = time.time()
np.set_printoptions(precision=4, suppress=True, linewidth=220)
for k, s in states.items():
    v = np.array([inv3R(s, R, sg) for R, sg in tests])
    print('%-10s' % k, np.round(v.real * 4096, 4), 'imag %.1e' % abs(v.imag).max(), flush=True)
print('inv3 time', time.time() - t, flush=True)
for k, s in states.items():
    t = time.time()
    v, _ = max_ipr(s, rng, restarts=3, iters=150)
    print(k, 'max IPR*64 = %.5f' % (v * 64), 'comp IPR*64 = %.5f' % ((abs(s) ** 4).sum() * 64), '%.1fs' % (time.time() - t), flush=True)
for k, s in states.items():
    print(k, 'max_U |<hex|U psi>| =', round(lu_overlap(H, s, rng, restarts=4), 5), flush=True)

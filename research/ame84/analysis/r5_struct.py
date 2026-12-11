"""STRUCTURE round 5. (A) all round-5 (8,4) endpoints (r5s1, r5s3, exploit_r4) + r4s2 reference:
cut-error distribution, Shor-Laflamme A_j (sum over all j-subsets, A_0 = 1) via purities, concentration of A3/A4 per subset,
per-site load, |psi| statistics, LU+perm-invariant fingerprint distance between states (sorted A(T) per |T|) to detect shared basins,
and party permutations preserving A(T) (fingerprint symmetry candidates).
(B) all round-5 AME(6,4) hits: inv3R (hexacode = 16), nnz, magnitude classes.
Cost: per_set_A ~2 s per (8,4) state; perm scan 40320 x 163 lookups ~1 s."""
import glob, itertools, sys, time
import numpy as np
sys.path.insert(0, '.'); sys.path.insert(0, 'analysis')
from engine.core import Problem
from lib import inv3R, hexacode_state
from r4_a84 import per_set_A

P8, P6 = Problem(8, 4), Problem(6, 4)
S3 = [(0, 1, 2), (1, 0, 2), (2, 1, 0), (0, 2, 1), (1, 2, 0), (2, 0, 1)]
r2 = np.random.default_rng(7); sig = tuple(S3[i] for i in r2.integers(1, 6, 4))

subsets = [T for k in range(9) for T in itertools.combinations(range(8), k)]
mask = {T: sum(1 << i for i in T) for T in subsets}
perms = np.array(list(itertools.permutations(range(8))))
bits = (np.arange(256)[:, None] >> np.arange(8)) & 1
img = np.zeros((len(perms), 256), dtype=np.int64)
for i in range(8):
    img += bits[:, i][None, :] << perms[:, i][:, None]
small = np.array([1 <= bin(t).count('1') <= 4 for t in range(256)])


def part_a():
    files = sorted(glob.glob('runs/2026121*_*/state_n8_d4_*.npy')) + ['runs/20261209-234632_r4s2/state_n8_d4_s0.npy',
                                                                     'runs/20261209-234859_r4s2/state_n8_d4_s1.npy']
    fps = {}
    for f in files:
        psi = np.load(f); psi = psi / np.linalg.norm(psi)
        tag = f.replace('/', '\\').split('\\')[-2][9:] + ':' + f.split('_')[-1][:-4]
        e = P8.cut_errors(psi)
        Aj, Aset = per_set_A(psi)
        fv = np.zeros(256)
        for T, v in Aset.items():
            fv[mask[T]] = v
        a = np.abs(psi).ravel() * 256
        print(f'\n== {tag}  max_err {e.max():.5f} min {e.min():.4f} mean {e.mean():.4f} CV {e.std()/e.mean():.3f}  2sum(e^2) {2*(e**2).sum():.3f}')
        print('   A_j', np.round(Aj, 4).tolist())
        print(f'   |psi|*256: CV {a.std()/a.mean():.3f}, frac<0.1 {np.mean(a<0.1):.3f}, max {a.max():.2f}; nnz(>1e-6) {(a>256e-6).sum()}')
        for k in (2, 3, 4):
            vals = np.array([Aset[T] for T in subsets if len(T) == k])
            srt = np.sort(vals)[::-1]
            top = sorted(((Aset[T], T) for T in subsets if len(T) == k), reverse=True)[:3]
            print(f'   A{k}(T): sum {vals.sum():.4f} max {srt[0]:.4f} top3-share {srt[:3].sum()/max(vals.sum(),1e-30):.3f} '
                  f'#<1e-4 {np.sum(vals<1e-4)}/{len(vals)} CV {vals.std()/max(vals.mean(),1e-30):.3f} top {[(round(v,4),T) for v,T in top]}')
        load = [sum(Aset[T] for T in subsets if 1 <= len(T) <= 4 and i in T) for i in range(8)]
        print('   per-site A1..4 load', np.round(load, 3).tolist())
        dev = np.abs(fv[img] - fv[None, :])[:, small].max(1)
        o = np.argsort(dev)
        print('   best fingerprint perms (dev):', [(perms[g].tolist(), round(float(dev[g]), 4)) for g in o[1:4]])
        # LU- and permutation-invariant fingerprint: sorted A(T) per |T| in 2..4
        fps[tag] = (e.max(), np.concatenate([np.sort([Aset[T] for T in subsets if len(T) == k]) for k in (2, 3, 4)]))
    print('\n== pairwise LU+perm-invariant fingerprint distance (max abs diff of sorted A(T), |T|=2..4); < 1e-3 => same orbit candidate')
    tags = list(fps)
    for i, t in enumerate(tags):
        row = [np.abs(fps[t][1] - fps[u][1]).max() for u in tags]
        close = [(tags[j], round(row[j], 4)) for j in np.argsort(row) if j != i][:2]
        print(f'   {t:34s} {fps[t][0]:.4f} nearest {close}')


def part_b():
    H, _ = hexacode_state()
    files = sorted(set(glob.glob('runs/2026120*-23[45]*_r5*/state_n6_d4_*.npy') + glob.glob('runs/2026121*_*/state_n6_d4_*.npy')))
    print('\n== AME(6,4) (I = 4096 tr[rho_{0123}^{x3} P_sig]; hexacode 16)')
    print('   hexacode I', round(inv3R(H, (0, 1, 2, 3), sig).real * 4096, 4))
    for f in files:
        s = np.load(f); s = s / np.linalg.norm(s)
        e = P6.metrics(s)['max_err']
        tag = f.replace('/', '\\').split('\\')[-2][9:] + ':' + f.split('_')[-1][:-4]
        if e > 1e-8:
            print(f'   {tag:40s} max_err {e:.2e} not AME'); continue
        Is = [inv3R(s, R, sig).real * 4096 for R in [(0, 1, 2, 3), (2, 3, 4, 5), (0, 2, 4, 5)]]
        a = np.abs(s).ravel() * 64
        mags = sorted(set(np.round(a[a > 1e-6], 3)))
        print(f'   {tag:40s} max_err {e:.1e} I {np.round(Is,4).tolist()} nnz {(a>1e-6).sum()} |psi|*64 levels {mags[:6]}{"..." if len(mags)>6 else ""}')


if __name__ == '__main__':
    t = time.time(); part_b(); part_a(); print('total %.1fs' % (time.time() - t))

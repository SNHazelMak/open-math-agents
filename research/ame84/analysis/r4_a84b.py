"""STRUCTURE round 4: residual party-permutation symmetry of the r4s2 (8,4) states.
Invariant fingerprint f(T) = A(T) (Shor-Laflamme per subset, all 256 subsets, A(empty) = 1); a permutation pi is a candidate
symmetry if max_T |f(pi T) - f(T)| < tol. Candidates are confirmed by LU overlap |<psi| U pi psi>| (polar ascent).
Cost: 256 purities (~2 s) + 40320 perms x 256 lookups (vectorised, ~3 s) + a few lu_overlaps (~6 s each)."""
import itertools, sys, time
import numpy as np
sys.path.insert(0, '.'); sys.path.insert(0, 'analysis')
from lib import lu_overlap
from r4_a84 import per_set_A, RUN, P


def main():
    rng = np.random.default_rng(6)
    subsets = [T for k in range(9) for T in itertools.combinations(range(8), k)]
    mask = {T: sum(1 << i for i in T) for T in subsets}
    for s in (0, 1):
        psi = np.load(f'{RUN}/state_n8_d4_s{s}.npy'); psi = psi / np.linalg.norm(psi)
        _, Aset = per_set_A(psi)
        f = np.zeros(256)
        for T, v in Aset.items():
            f[mask[T]] = v
        print(f'\nr4s2 s{s}')
        for k in (2, 3, 4):
            vals = sorted(((round(Aset[T], 4), T) for T in subsets if len(T) == k), reverse=True)
            print(f'  A{k}(T) top: {vals[:6]}  #zero(<1e-6): {sum(1 for v, _ in vals if abs(v) < 1e-6)}')
            if k == 4:
                print('  A4 zero sets:', [T for v, T in vals if abs(v) < 1e-4], ' A4 distinct values (3dp):', sorted(set(round(v, 3) for v, _ in vals)))
        perms = np.array(list(itertools.permutations(range(8))))
        idx = np.arange(256)
        bits = (idx[:, None] >> np.arange(8)) & 1  # 256 x 8
        img = np.zeros((len(perms), 256), dtype=np.int64)
        for i in range(8):
            img += bits[:, i][None, :] << perms[:, i][:, None]
        small = np.array([bin(t).count('1') <= 4 for t in range(256)])
        dev = np.abs(f[img] - f[None, :])[:, small].max(1)
        good = np.where(dev < 2e-3)[0]
        print(f'  perms preserving A(T) to 1e-3: {len(good)}; smallest nonidentity deviations: {np.sort(dev)[1:6].round(5).tolist()}')
        print('   candidates:', [perms[g].tolist() for g in good][:30])
        for g in good[:6]:
            p = perms[g]
            if (p == np.arange(8)).all():
                continue
            phi = psi.transpose(np.argsort(p))
            print(f'   pi={p.tolist()}  dev {dev[g]:.1e}  LU overlap {lu_overlap(psi, phi, rng, restarts=2, iters=150):.5f}', flush=True)


if __name__ == '__main__':
    t = time.time(); main(); print(f'total {time.time() - t:.1f}s')

"""STRUCTURE round 2: symmetries of the 0.6527 PSL(2,7) critical point and of the r2s3 3-uniform points.
Costs: S8 purity filter 40320 x 162 dict lookups (~2 s); Lie-algebra rank: 131072x120 real SVD (<1 s);
monomial V^{x8}: 24 perms x 65536 (instant); LU overlaps only for surviving candidates (~0.3 s each)."""
import glob, itertools, time, sys
import numpy as np
sys.path.insert(0, '.'); sys.path.insert(0, 'analysis')
from r2_a84 import analyse, marg, SUBS, n, d
from lib import lu_overlap, apply_site, haar
rng = np.random.default_rng(11)

A = np.load(glob.glob('runs/*205332_r1s3/state_n8_d4_s0.npy')[0]); A /= np.linalg.norm(A)
Bst = np.load(glob.glob('runs/*213511_r2s1/state_n8_d4_s1.npy')[0]); Bst /= np.linalg.norm(Bst)
if __name__ == '__main__':
  print('direct |<r1s3 0.6527 | r2s1 0.6527>| = %.6f' % abs(np.vdot(A, Bst)))
  t = time.time(); print('LU overlap (identity start) = %.6f  (%.1fs)' % (lu_overlap(A, Bst, rng, restarts=1, iters=80), time.time() - t))


def spectra_key(psi):
    K = {}
    for S in SUBS:
        ev = np.sort(np.clip(np.linalg.eigvalsh(marg(psi, S)), 0, None))
        K[S] = tuple(np.round(ev[-6:] * 4 ** len(S), 4)) + (round(float((ev ** 2).sum() * 4 ** len(S)), 5),)
    return K


def perm_candidates(psi):
    K = spectra_key(psi)
    cand = []
    for s in itertools.permutations(range(n)):
        if all(K[tuple(sorted(s[i] for i in S))] == K[S] for S in SUBS if len(S) >= 2):
            cand.append(s)
    return cand


def lie_dim(psi):
    """dim of {(h_p) traceless Hermitian : sum_p h_p psi in C psi} (continuous local symmetry)."""
    G = []
    for a in range(d):
        for b in range(a, d):
            if a == b:
                if a == d - 1: continue
                m = np.zeros((d, d), complex); m[a, a] = 1; m[d - 1, d - 1] = -1; G.append(m)
            else:
                m = np.zeros((d, d), complex); m[a, b] = m[b, a] = 1; G.append(m)
                m = np.zeros((d, d), complex); m[a, b] = -1j; m[b, a] = 1j; G.append(m)
    cols = []
    for p in range(n):
        for g in G:
            v = apply_site(psi, 1j * g, p).ravel()
            v = v - np.vdot(psi.ravel(), v) * psi.ravel()
            cols.append(np.concatenate([v.real, v.imag]))
    s = np.linalg.svd(np.array(cols).T, compute_uv=False)
    return int((s < 1e-6 * s[0]).sum()), s[-3:]


def monomial_global(psi):
    """V = Perm . diag(phase) with V^{x8} psi = lam psi ? (necessary |psi| = |pi^{x8} psi|, then fit phases)."""
    hits = []
    for pi in itertools.permutations(range(d)):
        idx = np.ix_(*[list(pi)] * n)
        phi = psi[idx]  # phi(x) = psi(pi(x))
        if np.abs(np.abs(phi) - np.abs(psi)).max() > 1e-6:
            continue
        # fit phases: ratio psi(x)/phi(x) = lam * prod_p e^{i th_{x_p}}
        r = np.where(abs(phi) > 1e-4, psi / np.where(abs(phi) > 1e-4, phi, 1), np.nan)
        ok = np.isfinite(r)
        # log-linear fit via site-0 differences
        th = np.zeros(d, complex)
        base = r[(0,) * n] if np.isfinite(r[(0,) * n]) else np.nanmean(r)
        for a in range(d):
            th[a] = np.nanmean(r[(a,) + (0,) * (n - 1)] / base) if np.isfinite(r[(a,) + (0,) * (n - 1)]) else 1
        pred = base * np.ones(r.shape, complex)
        for p in range(n):
            sh = [1] * n; sh[p] = d; pred = pred * th.reshape(sh)
        err = np.nanmax(abs(r - pred))
        hits.append((pi, np.round(np.angle(th) / (np.pi / 4), 3), err))
    return hits


for name, psi in [] if __name__ != '__main__' else [('PSL 0.6527 (205332 s0)', A)] + [('r2s3 3-uniform s%d' % i, np.load(f) / np.linalg.norm(np.load(f)))
                                                        for i, f in enumerate(sorted(glob.glob('runs/*213113_r2s3/state_n8_d4_*.npy')))]:
    print('\n==', name)
    t = time.time(); c = perm_candidates(psi)
    print('  perms preserving all marginal spectra (|S|=2..4): %d  (%.1fs)' % (len(c), time.time() - t))
    t = time.time(); k, s = lie_dim(psi)
    print('  continuous local-symmetry dim = %d (smallest sv %s) (%.1fs)' % (k, s, time.time() - t))
    print('  global monomial V^(x8) symmetries (perm part, phases in units of pi/4, fit err):')
    for h in monomial_global(psi):
        print('    ', h)
    if name.startswith('PSL'):
        np.save('analysis/r2_psl_cands.npy', np.array(c))

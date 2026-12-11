"""STRUCTURE round 3: minimal-support AME(6,4) hits that are NOT hexacode-LU-equivalent (inv != 16).
Rotate by the max-IPR local unitaries, read off support (64 entries), magnitudes, phases; test support linearity over F4
(up to per-site level relabeling) and the phase function. Cost: max_ipr ~0.3 s; 24^6 relabelings avoided -- we test
whether the support is an OA of strength 3 and fit phases as products of per-site phases (LU-diagonal freedom)."""
import glob, itertools, sys
import numpy as np
sys.path.insert(0, '.'); sys.path.insert(0, 'analysis')
from lib import max_ipr, apply_local, hexacode_state
np.set_printoptions(precision=3, suppress=True, linewidth=200)
rng = np.random.default_rng(5)
for pat in ['runs/*214614_r2s2/state_n6_d4_s2900.npy', 'runs/*223400_r3s3/state_n6_d4_s0.npy',
            'runs/*221715_r3s1_validate/state_n6_d4_s3100.npy']:
    s = np.load(glob.glob(pat)[0]); s /= np.linalg.norm(s)
    v, Us = max_ipr(s, rng, restarts=3, iters=300)
    r = apply_local(s, Us)
    idx = np.argwhere(abs(r) > 0.05)
    print('\n==', pat, ' maxIPR*64 = %.6f, #|entries|>0.05: %d, magnitudes*8 in [%.4f, %.4f]' % (
        v * 64, len(idx), abs(r[tuple(idx.T)]).min() * 8, abs(r[tuple(idx.T)]).max() * 8))
    if len(idx) != 64:
        continue
    # strength-3 OA check
    ok = all(len({tuple(row[list(T)]) for row in idx}) == 64 for T in itertools.combinations(range(6), 3))
    print('   support is OA(64,6,4,3):', ok)
    # remove product phases: fit theta_p(a) by least squares on log-phases (mod 2pi via iterative unwrapping on a spanning set)
    ph = np.angle(r[tuple(idx.T)])
    # linear model: ph(c) = g + sum_p t_p[c_p]  (mod 2pi). Solve with complex averaging (Gauss-Seidel on unit circle)
    z = np.exp(1j * ph); t = np.ones((6, 4), complex); g = 1
    for it in range(200):
        g = np.mean(z / np.prod([t[p][idx[:, p]] for p in range(6)], axis=0)); g /= abs(g)
        for p in range(6):
            rest = g * np.prod([t[q][idx[:, q]] for q in range(6) if q != p], axis=0)
            for a in range(4):
                m = idx[:, p] == a
                w = np.mean(z[m] / rest[m]); t[p][a] = w / abs(w)
    resid = z / (g * np.prod([t[p][idx[:, p]] for p in range(6)], axis=0))
    ra = np.angle(resid) / (np.pi / 4)
    print('   residual phases after removing product phases (units of pi/4), distinct values:', np.unique(np.round(ra, 2)))
    print('   max |residual phase| = %.3f rad' % np.abs(np.angle(resid)).max())

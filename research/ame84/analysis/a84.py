import glob, itertools, time, math, numpy as np, sys
sys.path.insert(0, 'analysis')
from lib import *
rng = np.random.default_rng(3)
np.set_printoptions(precision=4, suppress=True, linewidth=220)
P8 = Problem(8, 4)
# ideal AME(8,4) enumerator
n, d = 8, 4
Bk = [1.0 if k <= 4 else d ** (2 * k - n) for k in range(n + 1)]
Aid = [sum(math.comb(w, k) * (-1) ** (w - k) * Bk[k] for k in range(w + 1)) * math.comb(n, w) for w in range(n + 1)]
print('ideal A_w', np.array(Aid))

import importlib.util
spec = importlib.util.spec_from_file_location('r1s3', 'strategies/r1s3.py'); r1s3 = importlib.util.module_from_spec(spec); spec.loader.exec_module(r1s3)
G = r1s3._psl(7)
def key(S):
    S = tuple(sorted(S)); Sc = tuple(sorted(set(range(8)) - set(S))); return min(S, Sc)
orb = {}
for i, (S, _) in enumerate(P8.cuts):
    k = key(S)
    if k not in orb:
        for g in G: orb.setdefault(key([g[s] for s in S]), len(set(orb.values())))
lab = [orb[key(S)] for S, _ in P8.cuts]
for f in sorted(glob.glob('runs/*r1s3/state_n8_d4_*.npy')):
    psi = np.load(f); psi /= np.linalg.norm(psi)
    tag = f.split('\\')[-2][9:15] + f[-6:-4]
    e = P8.cut_errors(psi)
    sym = max(np.linalg.norm(psi - psi.transpose(g)) for g in G)
    print('\n==', tag, 'max_err %.4f mean %.4f  PSL(2,7) plain-invariance defect %.1e' % (e.max(), e.mean(), sym))
    for o in sorted(set(lab)):
        idx = [i for i in range(35) if lab[i] == o]
        print('  cut orbit %d size %2d  err %s' % (o, len(idx), np.unique(np.round(e[idx], 4))))
    # spectrum of D*rho_S on worst / best cut
    for i in [int(e.argmax()), int(e.argmin())]:
        M = P8.flatten(psi, P8.cuts[i]); ev = np.linalg.eigvalsh(256 * M @ M.conj().T)[::-1]
        print('  cut', P8.cuts[i][0], 'err %.4f' % e[i], 'D*eig top', ev[:6].round(3), 'bottom', ev[-4:].round(3),
              '#eig<0.5:', (ev < 0.5).sum(), '#>1.5:', (ev > 1.5).sum(), 'rank(>1e-6):', (ev > 1e-6).sum())
    t = time.time()
    A = weight_enumerator(psi)
    print('  A_w', A.round(4), ' (%.1fs)' % (time.time() - t))
    # LU-symmetry under transpositions (identity start)
    tr = []
    for a, b in itertools.combinations(range(8), 2):
        p = list(range(8)); p[a], p[b] = b, a
        tr.append(lu_overlap(psi, psi.transpose(p), rng, restarts=1, iters=60))
    print('  max_U|<psi|U P_(ab) psi>| over transpositions: min %.4f max %.4f' % (min(tr), max(tr)))
    ipr, _ = max_ipr(psi, rng, restarts=2, iters=100)
    print('  max IPR over LU * 4^4 = %.4f (minimal-support AME would be 1; comp basis %.4f)' % (ipr * 256, (abs(psi) ** 4).sum() * 256), flush=True)

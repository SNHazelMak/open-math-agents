"""STRUCTURE round 3: is the residual R_T = 256 rho_T - I of the r3s2 0.624 state built from ONE local operator per site
(a hidden local frame), across all 70 4-sets?  Cost: 70 x (256x256 marginal + 4 SVDs of 16x4096) ~ 2 s per state."""
import glob, itertools, sys
import numpy as np
sys.path.insert(0, '.'); sys.path.insert(0, 'analysis')
from r2_a84 import marg, n
np.set_printoptions(precision=2, suppress=True, linewidth=200)
F4S = list(itertools.combinations(range(n), 4))
for pat in ['runs/*220306_r3s2/state_n8_d4_s1.npy', 'runs/*220306_r3s2/state_n8_d4_s0.npy', 'runs/*213511_r2s1/state_n8_d4_s1.npy']:
    psi = np.load(glob.glob(pat)[0]); psi /= np.linalg.norm(psi)
    ops = {p: [] for p in range(n)}; frac = []; nrm = []
    for T in F4S:
        R = (256 * marg(psi, T) - np.eye(256)).reshape([4] * 8)
        nrm.append(np.linalg.norm(R) / 16)
        for j, p in enumerate(T):
            perm = [j, 4 + j] + [q for q in range(4) if q != j] + [4 + q for q in range(4) if q != j]
            u, s, _ = np.linalg.svd(R.transpose(perm).reshape(16, -1), full_matrices=False)
            frac.append(s[0] ** 2 / (s ** 2).sum())
            o = u[:, 0].reshape(4, 4); o = o / np.linalg.norm(o)
            ops[p].append(o)
    print('\n==', pat, ' top op-Schmidt weight fraction per (T,site): median %.2f min %.2f max %.2f' % (
        np.median(frac), min(frac), max(frac)))
    for p in range(n):
        O = np.array(ops[p]).reshape(35, 16)
        G = abs(O.conj() @ O.T)
        # cluster: count distinct operators (|overlap|>0.9)
        rem = list(range(35)); cl = []
        while rem:
            i = rem[0]; grp = [j for j in rem if G[i, j] > 0.9]; cl.append(len(grp)); rem = [j for j in rem if j not in grp]
        ev = np.linalg.eigvalsh(np.array(ops[p]).reshape(35, 16).T.conj() @ np.array(ops[p]).reshape(35, 16))[::-1]
        print('   site %d: clusters(|ov|>0.9) sizes %s; span spectrum %s' % (p, sorted(cl, reverse=True)[:6], (ev[:5] / 35).round(2)))
        if p == 0:
            O0 = ops[p][int(np.argmax(G.sum(1)))]
            print('     dominant op at site 0 eigenvalues (Hermitian part):', np.linalg.eigvalsh((O0 + O0.conj().T) / 2).round(3),
                  ' herm-ness %.2f' % (np.linalg.norm((O0 + O0.conj().T) / 2) / np.linalg.norm(O0)))

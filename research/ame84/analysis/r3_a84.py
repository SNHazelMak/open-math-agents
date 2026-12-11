"""STRUCTURE round 3: (8,4) near-solutions -- where the defect sits and what it looks like.
Costs per state: 255 marginals (<=256x256 matmul+eigh, ~1-2 s), perm filter 40320 x 162 lookups (~2 s),
operator-Schmidt of R_T: reshape 4096-dim op vector to 16 x 4096 per site (instant), lie_dim SVD 131072x120 (<1 s)."""
import glob, itertools, time, sys
import numpy as np
sys.path.insert(0, '.'); sys.path.insert(0, 'analysis')
from r2_a84 import analyse, marg, SUBS, n, d, P8
from r2_sym import perm_candidates, lie_dim
from lib import lu_overlap
np.set_printoptions(precision=3, suppress=True, linewidth=200)
rng = np.random.default_rng(31)
F4S = list(itertools.combinations(range(n), 4))


def resid_structure(psi, T):
    """R = 256 rho_T - I as operator on 4 sites; operator-Schmidt spectrum across site j | rest, j in T.
    Also the 'weight' decomposition: fraction of ||R||^2 that is genuinely 4-body (traceless on every site)."""
    R = 256 * marg(psi, T) - np.eye(256)
    R4 = R.reshape([4] * 8)  # kets a0..a3, bras b0..b3
    out = []
    for j in range(4):
        perm = [j, 4 + j] + [q for q in range(4) if q != j] + [4 + q for q in range(4) if q != j]
        M = R4.transpose(perm).reshape(16, -1)
        s = np.linalg.svd(M, compute_uv=False)
        out.append(s / s[0])
    return out


def main():
    files = {
        'r3s2 s1 (0.6240)': 'runs/*220306_r3s2/state_n8_d4_s1.npy',
        'r3s2 s0 (0.6281)': 'runs/*220306_r3s2/state_n8_d4_s0.npy',
        'PSL r2s1 s1 (0.6527)': 'runs/*213511_r2s1/state_n8_d4_s1.npy',
        'r2s3 s1 (A4=14)': 'runs/*213113_r2s3/state_n8_d4_s1.npy',
        'r2s3 s0 (A4=12)': 'runs/*213113_r2s3/state_n8_d4_s0.npy',
    }
    st = {}
    for name, pat in files.items():
        psi = np.load(glob.glob(pat)[0]); psi = psi / np.linalg.norm(psi)
        st[name] = psi
        t = time.time()
        _, B, flat, A, Aloc = analyse(psi)
        e = P8.cut_errors(psi)
        a4 = np.array([Aloc[T] for T in F4S])
        print(f'\n== {name}: max_err {e.max():.4f} mean {e.mean():.4f} 2sum e^2 {2*(e**2).sum():.3f} ({time.time()-t:.1f}s)')
        print('   A_0..4 (sum over all j-subsets, A_0=1):', A[:5].round(4))
        print('   sorted cut errors:', np.sort(e)[::-1].round(3))
        # cut error per complementary pair equals A4(T)+A4(Tc)?? report pair sums
        se = np.sort(a4)[::-1]
        print('   A4(T) per 4-set (70): max %.3f min %.3f mean %.3f; top-10 share %.2f; #>0.5*mean %d; CV %.2f' % (
            se[0], se[-1], se.mean(), se[:10].sum() / se.sum(), (a4 > 0.5 * a4.mean()).sum(), a4.std() / a4.mean()))
        # per-site and per-pair load of the A4 defect
        site = np.zeros(n); pair = np.zeros((n, n))
        for T, v in zip(F4S, a4):
            for i in T: site[i] += v
            for i, j in itertools.combinations(T, 2): pair[i, j] += v; pair[j, i] += v
        print('   per-site A4 load:', (site / site.mean()).round(3))
        pv = pair[np.triu_indices(n, 1)]
        print('   per-pair A4 load (rel.): min %.3f max %.3f' % ((pv / pv.mean()).min(), (pv / pv.mean()).max()))
        worst = F4S[int(np.argmax(a4))]
        sv = resid_structure(psi, worst)
        ev = np.linalg.eigvalsh(256 * marg(psi, worst))
        print('   worst 4-set', worst, 'spectrum of 256 rho_T: min %.3f max %.3f, #<0.1: %d, #>1.9: %d' % (
            ev.min(), ev.max(), (ev < 0.1).sum(), (ev > 1.9).sum()))
        for j, s in enumerate(sv):
            print('     op-Schmidt site %d|rest (rel sv, first 8):' % worst[j], s[:8].round(3), ' #>0.1:', (s > 0.1).sum())
        if 'PSL' not in name:
            t = time.time(); c = perm_candidates(psi)
            print('   perms preserving all |S|=2..4 marginal spectra:', len(c), '(%.1fs)' % (time.time() - t))
            k, s = lie_dim(psi)
            print('   continuous local-symmetry dim:', k, s)
    print('\n== LU distances (identity start, 1 restart, <=80 sweeps)')
    for a, b in [('r3s2 s1 (0.6240)', 'r2s3 s1 (A4=14)'), ('r3s2 s0 (0.6281)', 'r2s3 s0 (A4=12)'),
                 ('r3s2 s1 (0.6240)', 'r3s2 s0 (0.6281)'), ('r3s2 s1 (0.6240)', 'PSL r2s1 s1 (0.6527)')]:
        t = time.time()
        ov = lu_overlap(st[a], st[b], rng, restarts=1, iters=80)
        print('   %s vs %s: direct %.4f, LU %.4f (%.1fs)' % (a, b, abs(np.vdot(st[a], st[b])), ov, time.time() - t), flush=True)


if __name__ == '__main__':
    main()

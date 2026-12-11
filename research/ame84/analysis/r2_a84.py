"""STRUCTURE round 2: fingerprints of all saved (8,4) states.
Cost: per state 255 subsets, flatten+matmul <= 4^12 flops each, eigh <=256: ~1-2 s/state."""
import glob, itertools, math, time, sys
import numpy as np
sys.path.insert(0, '.')
from engine.core import Problem
np.set_printoptions(precision=4, suppress=True, linewidth=220)
n, d = 8, 4
P8 = Problem(n, d)
SUBS = [S for k in range(1, 5) for S in itertools.combinations(range(n), k)]


def marg(psi, S):
    Sc = [j for j in range(n) if j not in S]
    M = psi.transpose(list(S) + Sc).reshape(d ** len(S), -1)
    return M @ M.conj().T


def analyse(psi):
    psi = psi / np.linalg.norm(psi)
    B, flat = {(): 1.0}, {}
    for S in SUBS:
        ev = np.clip(np.linalg.eigvalsh(marg(psi, S)), 0, None)
        B[S] = d ** len(S) * (ev ** 2).sum()
        nz = ev[ev > 1e-7]
        flat[S] = (nz.max() - nz.min() < 1e-5, len(nz))
    # A_w (Shor-Laflamme, sum over all w-subsets, A_0 = 1); B for |S|>4 via complement: B(S) = d^{2|S|-n} B(Sc)
    def Bf(S):
        if len(S) <= 4:
            return B[tuple(S)]
        Sc = tuple(j for j in range(n) if j not in S)
        return d ** (2 * len(S) - n) * B[Sc]
    A = np.zeros(n + 1)
    Aloc = {}
    for k in range(5):
        for T in itertools.combinations(range(n), k):
            v = sum((-1) ** (k - j) * Bf(S) for j in range(k + 1) for S in itertools.combinations(T, j))
            A[k] += v
            Aloc[T] = v
    return psi, B, flat, A, Aloc


if __name__ == '__main__':
    files = sorted(glob.glob('runs/*/state_n8_d4_*.npy'))
    out = {}
    for f in files:
        t = time.time()
        psi, B, flat, A, Aloc = analyse(np.load(f))
        tag = f.split('\\')[-2][9:] + ':' + f.split('_')[-1][:-4]
        e = P8.cut_errors(psi)
        u, c = np.unique(np.round(e, 3), return_counts=True)
        nflat = sum(v[0] for v in flat.values())
        ranks = sorted(set(v[1] for S, v in flat.items() if len(S) == 4))
        A4loc = np.array([Aloc[T] for T in itertools.combinations(range(n), 4)])
        print(f'== {tag}  max_err {e.max():.4f}  2*sum err^2 {2 * (e ** 2).sum():.3f}  ({time.time() - t:.1f}s)')
        print('   cut-err histogram:', dict(zip(u.tolist(), c.tolist())))
        print('   A_0..4 =', A[:5].round(4), '  flat-spectrum subsets', nflat, '/', len(SUBS), ' 4-subset ranks', ranks)
        print('   per-4-subset A4(T): min %.3f max %.3f, #>0.05: %d of 70; top-5 share of A4 %.2f' % (
            A4loc.min(), A4loc.max(), (A4loc > 0.05).sum(), np.sort(A4loc)[-5:].sum() / A4loc.sum()))
        print('   nnz(|psi|>1e-6)=%d  IPR*4^4 (comp basis)=%.4f' % ((abs(psi) > 1e-6).sum(), (abs(psi) ** 4).sum() * 256))
        out[tag] = dict(B=B, A=A, A4loc=A4loc, e=e)
    np.save('analysis/r2_a84_fp.npy', out, allow_pickle=True)

"""STRUCTURE round 3: are rounds-2/3 AME(6,4) hits LU-equivalent to the hexacode? + local dimension of the AME(6,4) set.
Invariant: I = 4096 * tr[rho_R^{x3} (x) P_sig] (R=(0,1,2,3), the random sig of a64/a64b). The hexacode gives 16.000 for ALL
720 relabelings (round 1), so any state LU-equivalent to a relabeled hexacode must give 16 at the identity labelling.
Cost: one einsum on 256x256 rho^3 (~10 ms) per state.
Tangent space: at an AME state, cut c has U_c = 8 M_c unitary; first-order condition Herm(V_c U_c^+) = 0 for all 10 cuts.
Parametrise V = A U_1 (A anti-Hermitian, 4096 real dims, solves cut 1), build Gram of sum_{c>=2} ||Herm(V_c U_c^+)||^2,
nullity - 91 (LU orbit: 6*15 + global phase) = first-order dimension of the AME set mod LU.
Cost: 4096 basis vectors x 9 cuts x batched 64^3 complex matmul in chunks of 512 (~3e10 flop, ~10-20 s) + eigvalsh 4096 (~5-10 s)."""
import glob, itertools, time, sys
import numpy as np
sys.path.insert(0, '.'); sys.path.insert(0, 'analysis')
from lib import hexacode_state, inv3R, max_ipr, Problem
P6 = Problem(6, 4)
S3 = [(0, 1, 2), (1, 0, 2), (2, 1, 0), (0, 2, 1), (1, 2, 0), (2, 0, 1)]
r2 = np.random.default_rng(7); sig = tuple(S3[i] for i in r2.integers(1, 6, 4))


IU = np.triu_indices(64, 1)


def unpack(X):  # X: (4096, k) real -> (k, 64, 64) anti-Hermitian, isometric
    k = X.shape[1]
    A = np.zeros((k, 64, 64), complex)
    A[:, np.arange(64), np.arange(64)] = 1j * X[:64].T
    up = (X[64:2080].T + 1j * X[2080:].T) / np.sqrt(2)
    A[:, IU[0], IU[1]] = up
    A[:, IU[1], IU[0]] = -up.conj()
    return A


def pack(A):  # adjoint of unpack restricted to anti-Hermitian part
    S = 0.5 * (A - A.conj().transpose(0, 2, 1))
    d = S[:, np.arange(64), np.arange(64)].imag.T
    up = S[:, IU[0], IU[1]] * np.sqrt(2)
    return np.concatenate([d, up.real.T, up.imag.T])


def tangent_nullity(psi, k=140, maxiter=400):
    from scipy.sparse.linalg import LinearOperator, lobpcg
    perms = [S + Sc for S, Sc in P6.cuts]
    U = [8 * psi.transpose(p).reshape(64, 64) for p in perms]
    inv = [np.argsort(p) for p in perms]

    def to_cut(V64, a, b):  # V in cut-a layout (m,64,64) -> cut-b layout
        T = V64.reshape((-1,) + (4,) * 6).transpose([0] + [1 + i for i in inv[a]])
        return T.transpose([0] + [1 + i for i in perms[b]]).reshape(-1, 64, 64)

    def mv(X):
        X = X.reshape(4096, -1)
        V1 = unpack(X) @ U[0]
        acc = np.zeros_like(V1)
        for c in range(1, len(perms)):
            Vc = to_cut(V1, 0, c)
            Y = Vc @ U[c].conj().T
            Hm = 0.5 * (Y + Y.conj().transpose(0, 2, 1))
            acc += to_cut(Hm @ U[c], c, 0)
        return pack(acc @ U[0].conj().T)

    Op = LinearOperator((4096, 4096), matvec=mv, matmat=mv, dtype=float)
    rng = np.random.default_rng(0)
    X0 = rng.normal(size=(4096, k))
    ev, _ = lobpcg(Op, X0, largest=False, tol=1e-9, maxiter=maxiter)
    return np.sort(ev)


def main():
    H, _ = hexacode_state()
    states = {'hexacode': H}
    pats = ['*212616_r2s2', '*212639_r2s3', '*212754_r2s3', '*212834_r2s3_validate', '*212840_r2s1', '*213005_r2s2_validate',
            '*214614_r2s2', '*214621_r2s1', '*220207_r3s2_validate', '*220229_r3s2_validate', '*221715_r3s1_validate',
            '*223400_r3s3', '*224307_r3s3_validate']
    for pt in pats:
        for f in sorted(glob.glob('runs/' + pt + '/state_n6_d4_*.npy')):
            s = np.load(f); s = s / np.linalg.norm(s)
            states[f.split('\\')[-2][9:] + ':' + f.split('_')[-1][:-4]] = s
    rng = np.random.default_rng(3)
    res = {}
    for k, s in states.items():
        e = P6.metrics(s)['max_err']
        if e > 1e-8:
            print('%-28s max_err %.2e (not AME, skipped)' % (k, e)); continue
        v = inv3R(s, (0, 1, 2, 3), sig).real * 4096
        nnz = (abs(s) > 1e-6).sum()
        print('%-28s max_err %.1e  inv %.4f  nnz %4d  compIPR*64 %.4f' % (k, e, v, nnz, (abs(s) ** 4).sum() * 64), flush=True)
        res[k] = v
    print('\nmax_U IPR*64 (2 restarts) for non-hexacode-valued states:')
    for k, v in res.items():
        if abs(v - 16) > 1e-3 or k == 'hexacode':
            t = time.time(); m, _ = max_ipr(states[k], rng, restarts=2, iters=150)
            print('  %-28s %.4f (%.1fs)' % (k, m * 64, time.time() - t), flush=True)
    print('\nfirst-order tangent nullity (dim of AME set mod LU = nullity - 91):')
    pick = ['hexacode'] + [k for k, v in res.items() if abs(v - 16) > 0.5][:2]
    for k in pick:
        t = time.time(); ev = tangent_nullity(states[k])
        nul = int((ev < 1e-6).sum())
        print('  %-28s nullity %d -> mod-LU dim %d; smallest ev %s; next %s (%.1fs)' % (
            k, nul, nul - 91, ev[:2].round(10), ev[nul:nul + 3].round(5), time.time() - t), flush=True)


if __name__ == '__main__':
    main()

"""Numerical search for a point of the complexified sector variety V_C (lemma S3 analysis).

V_C = {(psi, phi) : T psi = mu psi, T phi = conj(mu) phi, and for every 4-subset A
       sum_{x_A} psi(x_A, y) phi(x_A, y') = delta_{y y'} / 256 },
mu = -i, T psi(y) = D(y_0) D(y_1) psi(y_{pi(0)}, ..., y_{pi(7)}),
pi = (0 4 2 6)(1 3 7 5), D = diag(1,1,-1,-1).
This convention is the one forced by the rotation rule S1.2 of plan.md (checked in verify script).

Loss: sum over the 35 balanced cuts of ||X_A^T Y_A - I||_F^2 with X_A = 16 Psi_A, Y_A = 16 Phi_A,
rows of Psi_A indexed by A (A contains site 0).  Zero loss <=> (psi, phi) in V_C.
NUMERICAL ONLY.
"""
import sys, itertools, json, time
import numpy as np
from scipy.optimize import minimize

PI = {0: 4, 4: 2, 2: 6, 6: 0, 1: 3, 3: 7, 7: 5, 5: 1}
PIINV = {v: k for k, v in PI.items()}
DV = np.array([1., 1., -1., -1.])
MU = -1j
CUTS = [c for c in itertools.combinations(range(8), 4) if 0 in c]
PERMS = [list(A) + [s for s in range(8) if s not in A] for A in CUTS]


def T(psi):
    # (T psi)[y] = D(y0) D(y1) psi[y_{pi(0)}, ..., y_{pi(7)}]
    # np.transpose(a, ax)[i] = a[j] with j[ax[k]] = i[k]; ax = pi^{-1} gives j[t] = i[pi(t)].
    out = np.transpose(psi, [PIINV[s] for s in range(8)])
    return out * DV[:, None, None, None, None, None, None, None] * DV[None, :, None, None, None, None, None, None]


def proj(a, mu):
    acc = np.zeros_like(a)
    cur = a.copy()
    for r in range(8):
        acc += mu ** (-r) * cur
        cur = T(cur)
    return acc / 8


def cut(psi, p):
    return np.transpose(psi, p).reshape(256, 256)


def uncut(M, p):
    inv = np.argsort(p)
    return np.transpose(M.reshape((4,) * 8), inv)


def loss_grad(psi, phi):
    L = 0.0
    gpsi = np.zeros_like(psi)
    gphi = np.zeros_like(phi)
    for p in PERMS:
        X = 16 * cut(psi, p)
        Y = 16 * cut(phi, p)
        M = X.T @ Y - np.eye(256)
        L += np.vdot(M, M).real
        gpsi += 16 * uncut(Y.conj() @ M.T, p)
        gphi += 16 * uncut(X.conj() @ M, p)
    return L, gpsi, gphi


def cut_errors(psi, phi):
    return [np.abs(16 * cut(psi, p).T @ (16 * cut(phi, p)) - np.eye(256)).max() for p in PERMS]


def run(seed, maxiter, init=None, hermitian=False):
    rng = np.random.default_rng(seed)
    N = 4 ** 8
    if init is None:
        a = (rng.normal(size=(4,) * 8) + 1j * rng.normal(size=(4,) * 8))
        b = (rng.normal(size=(4,) * 8) + 1j * rng.normal(size=(4,) * 8))
        psi0 = proj(a, MU); phi0 = proj(b, np.conj(MU))
        psi0 /= np.linalg.norm(psi0); phi0 /= np.linalg.norm(phi0)
    else:
        psi0, phi0 = init

    def unpack(v):
        psi = (v[:N] + 1j * v[N:2 * N]).reshape((4,) * 8)
        phi = (v[2 * N:3 * N] + 1j * v[3 * N:]).reshape((4,) * 8)
        psi = proj(psi, MU)
        if hermitian:
            return psi, psi.conj()
        return psi, proj(phi, np.conj(MU))

    def f(v):
        psi, phi = unpack(v)
        L, gp, gf = loss_grad(psi, phi)
        if hermitian:
            g = proj(gp + gf.conj(), MU)
            return L, np.concatenate([2 * g.real.ravel(), 2 * g.imag.ravel(), np.zeros(2 * N)])
        # gauge fix psi -> c psi, phi -> phi / c
        n1 = np.vdot(psi, psi).real; n2 = np.vdot(phi, phi).real
        L += (n1 - n2) ** 2
        gp = gp + 2 * (n1 - n2) * psi; gf = gf - 2 * (n1 - n2) * phi
        gp = proj(gp, MU); gf = proj(gf, np.conj(MU))
        g = np.concatenate([2 * gp.real.ravel(), 2 * gp.imag.ravel(), 2 * gf.real.ravel(), 2 * gf.imag.ravel()])
        return L, g

    v0 = np.concatenate([psi0.real.ravel(), psi0.imag.ravel(), phi0.real.ravel(), phi0.imag.ravel()])
    t = time.time()
    res = minimize(f, v0, jac=True, method='L-BFGS-B',
                   options={'maxiter': maxiter, 'maxcor': 30, 'ftol': 1e-30, 'gtol': 1e-14})
    psi, phi = unpack(res.x)
    errs = cut_errors(psi, phi)
    return psi, phi, res.fun, max(errs), time.time() - t, res.nit


if __name__ == '__main__':
    seeds = [int(s) for s in sys.argv[1].split(',')] if len(sys.argv) > 1 else [0]
    maxiter = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    herm = len(sys.argv) > 3 and sys.argv[3] == 'hermitian'
    best = None
    for s in seeds:
        psi, phi, L, me, dt, nit = run(s, maxiter, hermitian=herm)
        opn = max(np.linalg.norm(16 * cut(psi, p).T @ (16 * cut(phi, p)) - np.eye(256), 2) for p in PERMS)
        print(json.dumps({'mode': 'hermitian' if herm else 'bilinear', 'seed': s, 'loss': L,
                          'max_entry_err': me, 'max_opnorm_err': opn, 'norm_psi': float(np.linalg.norm(psi)),
                          'norm_phi': float(np.linalg.norm(phi)), 'nit': nit, 'sec': round(dt, 1)}), flush=True)
        if best is None or L < best[2]:
            best = (psi, phi, L, s)
    tag = 'hermitian' if herm else 'bilinear'
    np.save(__file__.replace('complex_search.py', f'complex_best_pair_{tag}.npy'), np.stack([best[0], best[1]]))

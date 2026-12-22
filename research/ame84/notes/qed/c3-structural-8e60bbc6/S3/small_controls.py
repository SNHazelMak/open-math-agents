"""Small controls for the complexified (bilinear) AME relaxation.

For n parties of local dimension d (n even, k = n/2) find psi, phi in (C^d)^{n} with
   sum_{x_A} psi(x_A, y) phi(x_A, y') = delta_{y y'} d^{-k}   for every |A| = k.
(For odd n use |A| = floor(n/2), rows = A, the condition being X_A^T Y_A = I on the smaller side.)
Real AME states give points with phi = conj(psi).  AME(4,2) and AME(7,2) do NOT exist
(Higuchi-Sudbery 2000; Huber-Guhne-Siewert 2017).  If the bilinear system has a solution in
these cases, the relaxation forgets positivity information essential to those no-go proofs.
Usage: python small_controls.py n d seeds maxiter     NUMERICAL ONLY (then refined, see output).
"""
import sys, itertools, json
import numpy as np
from scipy.optimize import minimize


def setup(n, d):
    k = n // 2
    cuts = [c for c in itertools.combinations(range(n), k) if (n % 2 == 1 or 0 in c)]
    perms = [list(A) + [s for s in range(n) if s not in A] for A in cuts]
    return k, perms


def lossgrad(psi, phi, n, d, k, perms):
    L = 0.0; gp = np.zeros_like(psi); gf = np.zeros_like(phi)
    for p in perms:
        inv = np.argsort(p)
        P = np.transpose(psi, p).reshape(d ** k, d ** (n - k))
        F = np.transpose(phi, p).reshape(d ** k, d ** (n - k))
        # condition: sum over the k sites in A gives delta on complement of size n-k >= k:
        # P^T F = d^{-k} I_{d^{n-k}} only possible if n-k <= k; else use contraction over A^c:
        if n - k == k:
            X, Y = P * d ** (k / 2), F * d ** (k / 2)
            M = X.T @ Y - np.eye(d ** k)
            L += np.vdot(M, M).real
            gX = Y.conj() @ M.T; gY = X.conj() @ M
        else:
            # contract over the larger side A^c (n-k sites): P F^T = d^{-k} I_{d^k}
            X, Y = P * d ** (k / 2), F * d ** (k / 2)
            M = X @ Y.T - np.eye(d ** k)
            L += np.vdot(M, M).real
            gX = M @ Y.conj(); gY = M.T @ X.conj()
        gp += d ** (k / 2) * np.transpose(gX.reshape((d,) * n), inv)
        gf += d ** (k / 2) * np.transpose(gY.reshape((d,) * n), inv)
    return L, gp, gf


def solve(n, d, seed, maxiter, real_mode=False):
    k, perms = setup(n, d)
    N = d ** n
    rng = np.random.default_rng(seed)
    v0 = rng.normal(size=4 * N) / np.sqrt(N)

    def unpack(v):
        psi = (v[:N] + 1j * v[N:2 * N]).reshape((d,) * n)
        if real_mode:
            phi = psi.conj()
        else:
            phi = (v[2 * N:3 * N] + 1j * v[3 * N:]).reshape((d,) * n)
        return psi, phi

    def f(v):
        psi, phi = unpack(v)
        L, gp, gf = lossgrad(psi, phi, n, d, k, perms)
        n1 = np.vdot(psi, psi).real; n2 = np.vdot(phi, phi).real
        L += (n1 - n2) ** 2
        gp = gp + 2 * (n1 - n2) * psi; gf = gf - 2 * (n1 - n2) * phi
        if real_mode:
            g = gp + gf.conj()
            return L, np.concatenate([2 * g.real.ravel(), 2 * g.imag.ravel(), np.zeros(2 * N)])
        return L, np.concatenate([2 * gp.real.ravel(), 2 * gp.imag.ravel(), 2 * gf.real.ravel(), 2 * gf.imag.ravel()])

    res = minimize(f, v0, jac=True, method='L-BFGS-B', options={'maxiter': maxiter, 'ftol': 1e-32, 'gtol': 1e-16})
    psi, phi = unpack(res.x)
    return psi, phi, res.fun


if __name__ == '__main__':
    n, d = int(sys.argv[1]), int(sys.argv[2])
    seeds = range(int(sys.argv[3])); maxiter = int(sys.argv[4])
    out = []
    for mode in (True, False):
        losses = []
        best = None
        for s in seeds:
            psi, phi, L = solve(n, d, s, maxiter, real_mode=mode)
            losses.append(L)
            if best is None or L < best[2]:
                best = (psi, phi, L)
        print(json.dumps({'n': n, 'd': d, 'mode': 'hermitian(phi=conj psi)' if mode else 'bilinear(phi free)',
                          'min_loss': min(losses), 'losses': sorted(losses)[:5]}), flush=True)
        if not mode:
            np.save(f'control_pair_n{n}_d{d}.npy', np.stack([best[0], best[1]]))

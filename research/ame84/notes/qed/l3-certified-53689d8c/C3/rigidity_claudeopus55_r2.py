"""NUMERICAL local-rigidity analysis at exact-looking zeros of feasible cut systems (C3, r2).

At a point W (eight 32x32 unitary blocks; cycle cut and twist exact) that is flat on every orbit
in a set S, linearise the flatness equations MM^dag = I of the S-representatives along
W_j -> W_j (I + X_j), X_j skew-Hermitian (8192 real directions).  The Gauss-Newton Gram
G = J^T J (8192 x 8192) is assembled column by column with the exact adjoint.  The kernel of J is
the Zariski tangent space of {flat on S} inside U(32)^8 at W; it always contains the 15-dimensional
tangent of the residual gauge (on-site U(2)xU(2) repeated on each half, minus a common phase).

usage: python rigidity_claudeopus55_r2.py NAME SETSPEC
   NAME   : key of witnesses_claudeopus55_r1.npz or a zero_*.npy file name
   SETSPEC: 'flat' (use every orbit on which the point is flat to 1e-12) or a comma list.
"""
import sys
import time
from pathlib import Path

import numpy as np

from c3_common_claudeopus55_r1 import (PERM_A, QS, SHAPE, TESTS, U_from_blocks, cut_errors_sq, cut_perm,
                                        psi_from_U)

HERE = Path(__file__).resolve().parent


def load(name):
    if name.endswith(".npy"):
        return list(np.load(HERE / name))
    return list(np.load(HERE / "witnesses_claudeopus55_r1.npz")[name])


def skew_basis():
    B = []
    for k in range(32):
        X = np.zeros((32, 32), complex)
        X[k, k] = 1j
        B.append(X)
    for k in range(32):
        for l in range(k + 1, 32):
            X = np.zeros((32, 32), complex)
            X[k, l], X[l, k] = 1 / np.sqrt(2), -1 / np.sqrt(2)
            B.append(X)
            Y = np.zeros((32, 32), complex)
            Y[k, l], Y[l, k] = 1j / np.sqrt(2), 1j / np.sqrt(2)
            B.append(Y)
    return np.array(B)  # (1024, 32, 32), orthonormal for Re tr(A^dag B)


def main():
    name, spec = sys.argv[1], sys.argv[2]
    W = load(name)
    U = U_from_blocks(W)
    unit = max(np.abs(w.conj().T @ w - np.eye(32)).max() for w in W)
    e = dict(zip(TESTS, cut_errors_sq(psi_from_U(U).ravel(), TESTS)))
    cuts = [c for c in TESTS if e[c] < 1e-12] if spec == "flat" else spec.split(",")
    print(f"point {name}: block unitarity err {unit:.1e}; e^2 per orbit:",
          " ".join(f"{c}:{e[c]:.1e}" for c in TESTS), flush=True)
    print(f"linearising flatness of {len(cuts)} orbits: {cuts}; max e^2 there {max(e[c] for c in cuts):.1e}")
    inv_A = np.argsort(PERM_A)
    t = U.reshape(SHAPE).transpose(inv_A)
    Ms = [t.transpose(cut_perm(c)).reshape(256, 256).copy() for c in cuts]
    perms = [cut_perm(c) for c in cuts]
    SB = skew_basis()
    n = 8 * 1024
    G = np.zeros((n, n))
    t0 = time.time()
    bs = 128
    SBm = SB.conj().reshape(1024, 1024)
    QALL = np.concatenate(QS, axis=1)
    MHs = [np.ascontiguousarray(M.conj().T) for M in Ms]

    def rmul(X, A):  # X (b,p,q) @ A (q,r), as one flat BLAS call
        b, p, q = X.shape
        return (np.ascontiguousarray(X).reshape(-1, q) @ A).reshape(b, p, A.shape[1])

    def lmul(A, X):  # A (r,p) @ X (b,p,q)
        return np.ascontiguousarray(rmul(X.transpose(0, 2, 1), A.T).transpose(0, 2, 1))

    for j in range(8):
        Qin, Qout = QS[j], QS[(j + 6) % 8]
        for s in range(0, 1024, bs):
            X = SB[s:s + bs]  # (b,32,32)
            dU = rmul(lmul(Qout, np.matmul(W[j], X)), Qin.conj().T)  # (b,256,256)
            dt = dU.reshape((-1,) + SHAPE).transpose((0,) + tuple(1 + inv_A))
            gU = np.zeros_like(dU)
            for M, MH, p in zip(Ms, MHs, perms):
                dM = np.ascontiguousarray(dt.transpose((0,) + tuple(1 + np.array(p)))).reshape(-1, 256, 256)
                H = rmul(dM, MH)
                L = H + H.conj().transpose(0, 2, 1)
                gM = 2 * rmul(L, M)
                g = gM.reshape((-1,) + SHAPE).transpose((0,) + tuple(1 + np.argsort(p)))
                gU += g.transpose((0,) + tuple(1 + np.array(PERM_A))).reshape(-1, 256, 256)
            # adjoint of X_i -> Qout W_i X_i Qin^dag, for every block i, projected on the basis
            Z = lmul(QALL.conj().T, rmul(gU, QALL))  # Q^dag gU Q, all blocks at once
            for i in range(8):
                o = (i + 6) % 8
                Ai = lmul(W[i].conj().T, Z[:, 32 * o:32 * o + 32, 32 * i:32 * i + 32])  # (b,32,32)
                coeff = (SBm @ Ai.reshape(-1, 1024).T).real  # (1024, b): Re tr(SB_k^dag Ai)
                G[1024 * i:1024 * i + 1024, 1024 * j + s:1024 * j + s + bs] = coeff
        print(f"  block {j} done, {time.time()-t0:.0f}s", flush=True)
    asym = np.abs(G - G.T).max() / np.abs(G).max()
    rng = np.random.default_rng(5)
    v = rng.normal(size=n)
    Xv = [np.einsum("k,kab->ab", v[1024 * i:1024 * i + 1024], SB) for i in range(8)]
    dUv = sum(QS[(i + 6) % 8] @ W[i] @ Xv[i] @ QS[i].conj().T for i in range(8))
    dtv = dUv.reshape(SHAPE).transpose(inv_A)
    direct = 0.0
    for M, p in zip(Ms, perms):
        dM = dtv.transpose(p).reshape(256, 256)
        L = dM @ M.conj().T + M @ dM.conj().T
        direct += np.vdot(L, L).real
    print(f"check v^T G v = {v @ G @ v:.6e} vs direct sum ||L_C(v)||^2 = {direct:.6e}", flush=True)
    G = (G + G.T) / 2
    ev = np.linalg.eigvalsh(G)
    print(f"Gram symmetric to rel {asym:.1e}; largest eigenvalue {ev[-1]:.4e}")
    print("smallest 40 eigenvalues:", " ".join(f"{v:.2e}" for v in ev[:40]))
    for thr in (1e-10, 1e-8, 1e-6, 1e-4):
        print(f"  #eigenvalues < {thr:.0e} * max: {int(np.sum(ev < thr * ev[-1]))}")
    k = int(np.argmax(np.diff(np.log10(np.maximum(ev[:200], 1e-30)))))
    print(f"largest log-gap among the 200 smallest: between #{k+1} ({ev[k]:.2e}) and #{k+2} ({ev[k+1]:.2e})")
    np.save(HERE / f"rigidity_eigs_{name.replace('.npy','')}_claudeopus55_r2.npy", ev)


if __name__ == "__main__":
    main()

"""Fit LU-twisted symmetries (x)U_i P_pi to a state by polar ascent; report overlaps and monodromy spectra."""
import sys
import numpy as np
from twist import *


def haar(rng):
    z = (rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))) / np.sqrt(2)
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / np.abs(np.diag(r)))


def env(psi, phi, Us, i):
    ops = {j: Us[j] for j in range(N) if j != i}
    x = apply_local(phi, ops)
    axes = [j for j in range(N) if j != i]
    return np.tensordot(np.conj(psi.reshape(SHAPE)), x, axes=(axes, axes))  # E[a,b]


def polar_fit(psi, pi, rng, sweeps=200, Us=None):
    phi = apply_perm(psi, pi)
    Us = [haar(rng) for _ in range(N)] if Us is None else [u.copy() for u in Us]
    f = 0
    for sw in range(sweeps):
        for i in range(N):
            E = env(psi, phi, Us, i)
            f = np.sum(Us[i] * E)
            ph = np.conj(f) / abs(f) if abs(f) > 0 else 1.0
            B = (E * ph).T
            W, S, Vh = np.linalg.svd(B)
            Us[i] = Vh.conj().T @ W.conj().T
        f = np.sum(Us[N - 1] * env(psi, phi, Us, N - 1))
    return abs(f), f, Us


def monodromy(Us, pi):
    out = []
    for c in cycles(pi):
        a = c[0]
        M = np.eye(4, dtype=complex)
        # M = U_a U_{pi^{L-1} a} ... U_{pi a}
        seq = [a] + c[1:][::-1]
        for s in seq:
            M = M @ Us[s]
        out.append((c, M))
    return out


def gauge(Us, pi):
    """Local A with A T A^-1 = Dg P_pi, Dg diagonal on cycle starts. Returns A list, diag dict, eigvecs."""
    A = [None] * N
    diag = {}
    for c, M in monodromy(Us, pi):
        a = c[0]
        lam, V = np.linalg.eig(M)
        # M unitary; make V unitary via Schur for safety
        from scipy.linalg import schur
        Tm, Z = schur(M, output="complex")
        lam = np.diag(Tm)
        A[a] = Z.conj().T
        diag[a] = lam
        prev = a
        for k in c[1:]:
            A[k] = A[prev] @ np.linalg.inv(Us[k])
            prev = k
    return A, diag


if __name__ == "__main__":
    path = sys.argv[1]
    psi = np.load(path).ravel()
    psi /= np.linalg.norm(psi)
    print("max_err", PB.metrics(psi.reshape(SHAPE))["max_err"])
    rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    for name, pi in [("g3", G3), ("g2", G2), ("h6", H6)]:
        best = None
        for r in range(4):
            a, f, Us = polar_fit(psi, pi, rng, sweeps=60)
            if best is None or a > best[0]:
                best = (a, f, Us)
            print(name, "restart", r, "overlap", round(a, 5), flush=True)
        a, f, Us = best
        np.save(f"fit_{name}.npy", np.array(Us))
        for c, M in monodromy(Us, pi):
            ang = np.sort(np.angle(np.linalg.eigvals(M) / np.linalg.det(M) ** 0.25)) / (2 * np.pi)
            print(name, "cycle", c, "monodromy eig angles/2pi (det-normalised)", np.round(ang, 4),
                  "phase f", np.round(np.angle(f) / (2 * np.pi), 4))

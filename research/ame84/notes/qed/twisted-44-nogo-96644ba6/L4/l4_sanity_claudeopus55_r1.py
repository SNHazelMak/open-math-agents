"""Numerical sanity check of lemma L4 (not part of the proof).

Builds T = D_0 D_1 P_pi directly on (C^4)^{(x)8} (site j moves to pi(j)),
checks T = R (x) R in the ordering A=(0,4,2,6) | B=(1,3,7,5), builds the
spectral blocks H_j of R, and for several sector vectors psi (generic,
near-flat, and with singular blocks) forms the blockwise polar factor U and
phi = F_A^{-1}(U/16).  It then checks, on all 35 cuts,
    ||psi-phi|| <= e_A(psi),  T phi = mu phi,  e_A(phi) = 0,
    e_C(phi) <= e_C(psi) + 32 e_A(psi),  max e(phi) <= 33 max e(psi).
"""
from itertools import combinations
import numpy as np

rng = np.random.default_rng(20261212)
PI = (4, 3, 6, 7, 2, 1, 0, 5)
INV = tuple(PI.index(k) for k in range(8))
A, B = (0, 4, 2, 6), (1, 3, 7, 5)
DSIGN = np.array([1, 1, -1, -1], dtype=complex)
ZETA = np.exp(2j * np.pi / 8)


def T(psi):
    out = np.transpose(psi, INV).copy()
    out *= DSIGN[:, None, None, None, None, None, None, None]
    out *= DSIGN[None, :, None, None, None, None, None, None]
    return out


def R(v):  # v of shape (4,4,4,4): positions within a half; pos k -> k+1, then D at pos 0
    out = np.transpose(v, (3, 0, 1, 2)).copy()
    out *= DSIGN[:, None, None, None]
    return out


def flat_A(psi):
    return psi.transpose(A + B).reshape(256, 256)


def unflat_A(F):
    return F.reshape((4,) * 8).transpose(np.argsort(A + B))


def err(psi, C):
    rest = tuple(k for k in range(8) if k not in C)
    M = psi.transpose(tuple(C) + rest).reshape(256, 256)
    return 16 * np.linalg.norm(M @ M.conj().T - np.eye(256) / 256)


CUTS = [c for c in combinations(range(8), 4) if 0 in c]
assert len(CUTS) == 35

Rmat = np.stack([R(e.reshape(4, 4, 4, 4)).reshape(256) for e in np.eye(256, dtype=complex)], axis=1)
assert np.allclose(Rmat @ Rmat.T, np.eye(256)) and np.allclose(Rmat.imag, 0)
assert np.allclose(np.linalg.matrix_power(Rmat, 8), np.eye(256))

# T = R (x) R in the A|B ordering: coefficient matrix F -> R F R^T
G = (rng.normal(size=(4,) * 8) + 1j * rng.normal(size=(4,) * 8))
assert np.allclose(flat_A(T(G)), Rmat @ flat_A(G) @ Rmat.T)

H = []
for j in range(8):
    P = sum(ZETA ** (-j * k) * np.linalg.matrix_power(Rmat, k) for k in range(8)) / 8
    w, Q = np.linalg.eigh((P + P.conj().T) / 2)
    basis = Q[:, w > 0.5]
    assert basis.shape[1] == 32, basis.shape
    H.append(basis)
print("dim H_j = 32 for all j; T = R(x)R verified numerically")


def sector_state(m, sing=()):
    """Random X with X H_j -> H_{j+m}; blocks listed in sing get rank deficiency."""
    X = np.zeros((256, 256), complex)
    for j in range(8):
        K = rng.normal(size=(32, 32)) + 1j * rng.normal(size=(32, 32))
        if j in sing:
            u, s, vh = np.linalg.svd(K)
            s[-10:] = 0
            K = (u * s) @ vh
        X += H[(j + m) % 8] @ K @ H[j].conj().T
    return X


def polar_blocks(X, m):
    U = np.zeros_like(X)
    for j in range(8):
        K = H[(j + m) % 8].conj().T @ X @ H[j]
        u, s, vh = np.linalg.svd(K)  # full SVD: completes singular vectors
        U += H[(j + m) % 8] @ (u @ vh) @ H[j].conj().T
    return U


def check(X, m, label):
    mu = ZETA ** m
    X = 16 * X / np.linalg.norm(X)
    psi = unflat_A(X / 16)
    assert np.allclose(T(psi), mu * psi)
    U = polar_blocks(X, m)
    assert np.allclose(U @ U.conj().T, np.eye(256))
    phi = unflat_A(U / 16)
    assert np.allclose(T(phi), mu * phi) and abs(np.linalg.norm(phi) - 1) < 1e-12
    eps = np.array([err(psi, c) for c in CUTS])
    eph = np.array([err(phi, c) for c in CUTS])
    eA = err(psi, A)
    dist = np.linalg.norm(psi - phi)
    assert dist <= eA + 1e-12
    assert err(phi, A) < 1e-12
    assert np.all(eph <= eps + 32 * eA + 1e-12)
    assert eph.max() <= 33 * eps.max() + 1e-12
    print(f"{label:28s} mu=zeta^{m}: eA(psi)={eA:.4e} ||psi-phi||={dist:.4e} "
          f"max e(psi)={eps.max():.4e} max e(phi)={eph.max():.4e} "
          f"max_C [e_C(phi)-e_C(psi)]/eA={np.max(eph - eps) / eA:.3f}")


for m in (6, 2, 0, 4, 1):  # zeta^6 = -i first
    check(sector_state(m), m, "generic")
    check(sector_state(m, sing=(0, 3, 5)), m, "singular blocks 0,3,5")
    U0 = polar_blocks(sector_state(m), m)
    for eps in (1e-2, 1e-4):
        check(U0 + eps * 16 * sector_state(m) / np.linalg.norm(sector_state(m)), m,
              f"near-flat eps={eps:g}")
print("All L4 inequalities hold on every test (numerical).")

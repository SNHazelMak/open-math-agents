"""Independent verifier checks for C2/proof_gpt62astra_r1.md.

Exact (integer) checks: R = D_0 P, J R J^T = R^{-1}, R U_0 R^{-1} = -i U_0,
group relations S^8 = F^2 = 1, F S F = S^{-1} on permutation/phase data.
Numerical (float, sanity only): character preservation of S, F on a random
sector unitary; transport of all 70 cut spectra; first-variation formula;
gauge rows of cayley.py equal tr(HK)/8; phase-orbit polynomial p(t).
"""
import sys
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.linalg import expm

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "aletheia" / "d92ee5fb-323e-4e01-afa9-c546b27d9322"))
import cayley  # noqa: E402

n = 256
rng = np.random.default_rng(20261220)
orbs, dest, phase = cayley.frame(4, 2)


def r(w):
    return (((w << 2) % n) | (w >> 6)) ^ 2


def rev(w):
    return sum(((w >> (2 * j)) & 3) << (2 * (3 - j)) for j in range(4))


def pmat(f):
    M = np.zeros((n, n), dtype=np.int64)
    for w in range(n):
        M[f(w), w] = 1
    return M


R, J = pmat(r), pmat(rev)
Rinv = R.T
assert np.array_equal(R @ Rinv, np.eye(n, dtype=np.int64))
P = pmat(lambda w: ((w << 2) % n) | (w >> 6))
D0 = pmat(lambda w: w ^ 2)
assert np.array_equal(R, D0 @ P)
assert np.array_equal(J @ R @ J.T, Rinv)
assert np.array_equal(np.linalg.matrix_power(R, 8), np.eye(n, dtype=np.int64))
print("exact: R = D0 P, J R J^T = R^-1, R^8 = I")

U0 = np.zeros((n, n), dtype=complex)
for j in range(n):
    U0[dest[j], j] = 1j ** int(phase[j])
assert np.allclose(R @ U0 @ Rinv, -1j * U0) and np.allclose(U0.conj().T @ U0, np.eye(n))
print("exact data: R U0 R^-1 = -i U0, U0 unitary (Gaussian monomial)")

S = lambda U: R @ U
F = lambda U: J @ U.conj() @ J.T

H0 = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
H0 = H0 + H0.conj().T
Hs = sum(np.linalg.matrix_power(R, k) @ H0 @ np.linalg.matrix_power(Rinv, k) for k in range(8)) / 8
Hs *= 1.5 / np.max(np.abs(np.linalg.eigvalsh(Hs)))  # eigenphases in [-1.5, 1.5], away from the pole
V = expm(1j * Hs)
U = U0 @ V
char = lambda X: np.max(np.abs(R @ X @ Rinv + 1j * X))
print("character residuals U, S(U), F(U), S^3F(U):",
      [f"{char(X):.1e}" for X in (U, S(U), F(U), S(S(S(F(U)))))])
X = U
for _ in range(8):
    X = S(X)
print("S^8-1, F^2-1, FSF-S^-1:", f"{np.max(np.abs(X-U)):.1e}", f"{np.max(np.abs(F(F(U))-U)):.1e}",
      f"{np.max(np.abs(F(S(F(U))) - Rinv @ U)):.1e}")

A, B = (0, 4, 2, 6), (1, 3, 7, 5)
axis = {A[j]: 3 - j for j in range(4)} | {B[j]: 7 - j for j in range(4)}


def spectra(Umat):
    psi = (Umat / 16).reshape((4,) * 8)
    out = {}
    for C in combinations(range(8), 4):
        ax = [axis[s] for s in C]
        rest = [a for a in range(8) if a not in ax]
        M = np.transpose(psi, ax + rest).reshape(256, 256)
        out[frozenset(C)] = np.sort(np.linalg.svd(M, compute_uv=False))
    return out


shiftA = {A[j]: A[(j + 1) % 4] for j in range(4)} | {b: b for b in B}
refl = {A[j]: A[3 - j] for j in range(4)} | {B[j]: B[3 - j] for j in range(4)}
sp0 = spectra(U)
for name, g, pi in (("S", S, shiftA), ("F", F, refl)):
    sg = spectra(g(U))
    err = max(np.max(np.abs(sg[frozenset(pi[s] for s in C)] - sp0[C])) for C in sp0)
    print(f"{name}: max |Schmidt spectrum of image cut pi(C) - spectrum of C| over 70 cuts = {err:.1e}")
print("non-flatness of random U (max over cuts of max|s-1/16|):",
      f"{max(np.max(np.abs(v - 1/16)) for v in sp0.values()):.3f}")

Hc = -1j * (V - np.eye(n)) @ np.linalg.inv(V + np.eye(n))
assert np.allclose(Hc, Hc.conj().T, atol=1e-8) and np.allclose(Hc @ R, R @ Hc, atol=1e-8)
assert np.allclose(np.linalg.inv(np.eye(n) + V) @ V, (np.eye(n) + 1j * Hc) / 2, atol=1e-8)
gens = [(re + 1j * im).astype(complex) for re, im in cayley.onsite(4, 2)]
ld = lambda M: np.linalg.slogdet(M)[1]
eps = 1e-5
worst = 0.0
for K in gens[1:4]:
    assert np.allclose(K @ R, R @ K)
    Ek = lambda t: expm(1j * t * K)
    fd_r = (ld(np.eye(n) + V @ Ek(eps)) - ld(np.eye(n) + V @ Ek(-eps))) / (2 * eps)
    fd_l = (ld(np.eye(n) + U0.conj().T @ Ek(eps) @ U) - ld(np.eye(n) + U0.conj().T @ Ek(-eps) @ U)) / (2 * eps)
    pr = -np.trace(Hc @ K).real / 2
    pl = -np.trace(Hc @ U0.conj().T @ K @ U0).real / 2
    worst = max(worst, abs(fd_r - pr) / (1 + abs(pr)), abs(fd_l - pl) / (1 + abs(pl)))
print(f"first variation, right/left, relative error: {worst:.1e}")

h = np.linalg.eigvalsh(Hc)
for t in (0.3, 1.1, 2.5):
    lhs = np.exp(ld(np.eye(n) + np.exp(1j * t) * V) - ld(np.eye(n) + V))
    rhs = abs(np.prod(np.cos(t / 2) - h * np.sin(t / 2)))
    assert abs(np.log(lhs) - np.log(rhs)) < 1e-8
print("phase orbit |det(I+e^{it}V)|/|det(I+V)| = |prod(cos(t/2)-h sin(t/2))| checked")

_, _, _, coords, mat, sel = cayley.gauge(4, 2)
x = np.array([(Hc[orbs[a, 0], orbs[b, d]].imag if im else Hc[orbs[a, 0], orbs[b, d]].real)
              for a, b, d, im, fac in coords])
Ks = [gens[0]]
for K in gens[1:]:
    Ks += [K, U0.conj().T @ K @ U0]
tr = np.array([np.trace(Hc @ K).real for K in Ks]) / 8
print(f"gauge rows (cayley.py) vs tr(HK)/8 for I, K_i, U0^+ K_i U0: max diff {np.max(np.abs(mat @ x - tr)):.1e}"
      f", rows {mat.shape[0]}")

for k, eps_ in [(k, e) for k in range(8) for e in (0, 1)]:
    g = (lambda W, k=k, e=eps_: np.linalg.matrix_power(R, k) @ (F(W) if e else W))
    Wg = U0.conj().T @ g(U0 @ V)
    assert np.allclose(R @ Wg @ Rinv, Wg)
print("U0^+ g(U0 V) commutes with R for all 16 words S^k F^e (images stay in the centralizer)")

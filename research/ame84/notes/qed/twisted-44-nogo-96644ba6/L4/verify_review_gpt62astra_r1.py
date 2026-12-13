"""Verifier checks for L4/proof_gpt62astra_r1.md.

Part 1 (exact integer): T = D_0 D_1 P_pi equals R (x) R in the ordered halves
A=(0,4,2,6), B=(1,3,7,5), for both permutation-operator conventions; traces of
R^k, R^4 = D^{(x)4}, R^8 = I.
Part 2 (numerical, float64): stress-test the L4 construction (block SVD
polar part) in all eight sectors, including singular / zero blocks, and check
every inequality claimed by L4 on all 35 balanced cuts.
"""

from itertools import combinations, product

import numpy as np

PI = {0: 4, 4: 2, 2: 6, 6: 0, 1: 3, 3: 7, 7: 5, 5: 1}
A = (0, 4, 2, 6)
B = (1, 3, 7, 5)
d = (1, 1, -1, -1)


def idx(digits):
    v = 0
    for t in digits:
        v = 4 * v + t
    return v


# ---------- Part 1: exact ----------
def T_perm(conv):
    """Return (target index, sign) for T|x> for each basis word x."""
    out = []
    for x in product(range(4), repeat=8):
        y = [0] * 8
        for j in range(8):
            if conv == 1:      # content of site j moves to site pi(j)
                y[PI[j]] = x[j]
            else:              # content of site pi(j) moves to site j
                y[j] = x[PI[j]]
        out.append((idx(y), d[y[0]] * d[y[1]]))
    return out


def R_perm(conv):
    out = []
    for x in product(range(4), repeat=4):
        if conv == 1:
            y = (x[3], x[0], x[1], x[2])
        else:
            y = (x[1], x[2], x[3], x[0])
        out.append((idx(y), d[y[0]]))
    return out


def full_index_from_halves(a, b):
    xa = [(a >> (2 * (3 - p))) & 3 for p in range(4)]
    xb = [(b >> (2 * (3 - p))) & 3 for p in range(4)]
    x = [0] * 8
    for p in range(4):
        x[A[p]] = xa[p]
        x[B[p]] = xb[p]
    return idx(x)


HALF2FULL = np.array([[full_index_from_halves(a, b) for b in range(256)]
                      for a in range(256)])

for conv in (1, 2):
    T = T_perm(conv)
    R = R_perm(conv)
    ok = True
    for a in range(256):
        for b in range(256):
            ya, sa = R[a]
            yb, sb = R[b]
            ty, ts = T[HALF2FULL[a, b]]
            if ty != HALF2FULL[ya, yb] or ts != sa * sb:
                ok = False
    print(f"conv {conv}: T == R (x) R in ordered halves: {ok}")
    Rm = np.zeros((256, 256), dtype=np.int64)
    for x, (y, s) in enumerate(R):
        Rm[y, x] = s
    P = np.eye(256, dtype=np.int64)
    traces = []
    for k in range(9):
        traces.append(int(np.trace(P)))
        if k == 4:
            Dm = np.diag([int(np.prod([d[t] for t in w]))
                          for w in product(range(4), repeat=4)])
            print(f"conv {conv}: R^4 == D^(x)4: {np.array_equal(P, Dm)}")
        if k == 8:
            print(f"conv {conv}: R^8 == I: {np.array_equal(P, np.eye(256, dtype=np.int64))}")
        P = Rm @ P
    print(f"conv {conv}: tr R^k, k=0..8: {traces}")

# ---------- Part 2: numerical stress test (convention 1) ----------
R = R_perm(1)
Rm = np.zeros((256, 256))
for x, (y, s) in enumerate(R):
    Rm[y, x] = s
zeta = np.exp(2j * np.pi / 8)
Q = []
for j in range(8):
    Pj = sum(zeta ** (-j * k) * np.linalg.matrix_power(Rm, k) for k in range(8)) / 8
    w, v = np.linalg.eigh((Pj + Pj.conj().T) / 2)
    basis = v[:, w > 0.5]
    assert basis.shape[1] == 32
    Q.append(basis)
Qall = np.hstack(Q)
print("numerical: orthonormal eigenbasis error",
      np.abs(Qall.conj().T @ Qall - np.eye(256)).max())

Tfull = T_perm(1)
T_tgt = np.array([t for t, _ in Tfull])
T_sgn = np.array([s for _, s in Tfull])


def apply_T(psi):
    out = np.zeros_like(psi)
    out[T_tgt] = T_sgn * psi
    return out


def full_from_X(X):
    psi = np.zeros(4 ** 8, dtype=complex)
    psi[HALF2FULL.ravel()] = (X / 16).ravel()
    return psi


CUTS = [c for c in combinations(range(8), 4) if 0 in c]


def errors(psi):
    t = psi.reshape((4,) * 8)
    res = {}
    for c in CUTS:
        rest = tuple(s for s in range(8) if s not in c)
        M = np.transpose(t, c + rest).reshape(256, 256)
        rho = M @ M.conj().T
        res[c] = 16 * np.linalg.norm(rho - np.eye(256) / 256)
    return res


def blocks(X, m):
    return [Q[(j + m) % 8].conj().T @ X @ Q[j] for j in range(8)]


def assemble(Bl, m):
    return sum(Q[(j + m) % 8] @ Bl[j] @ Q[j].conj().T for j in range(8))


def l4_construction(X, m):
    Us = []
    for Bj in blocks(X, m):
        L, s, Vh = np.linalg.svd(Bj)  # full SVD, handles singular blocks
        Us.append(L @ Vh)
    return assemble(Us, m)


rng = np.random.default_rng(20261212)


def rand_c(*shape):
    return rng.normal(size=shape) + 1j * rng.normal(size=shape)


def make_cases(m):
    cases = []
    cases.append(("random", [rand_c(32, 32) for _ in range(8)]))
    Bl = [rand_c(32, 32) for _ in range(8)]
    for j in (1, 4, 6):
        Bl[j] = np.zeros((32, 32))
    cases.append(("three zero blocks", Bl))
    Bl = [np.zeros((32, 32), dtype=complex) for _ in range(8)]
    Bl[3] = rand_c(32, 32)
    cases.append(("one nonzero block", Bl))
    Bl = [rand_c(32, 5) @ rand_c(5, 32) for _ in range(8)]
    cases.append(("rank-5 blocks", Bl))
    U0 = [np.linalg.qr(rand_c(32, 32))[0] for _ in range(8)]
    cases.append(("flat + 1e-3", [u + 1e-3 * rand_c(32, 32) for u in U0]))
    cases.append(("flat + 1e-1", [u + 1e-1 * rand_c(32, 32) for u in U0]))
    Bl = [rand_c(32, 32) for _ in range(8)]
    Bl[0] *= 30
    cases.append(("one dominant block", Bl))
    return cases


worst_dist = 0.0
worst_cut_slack = -np.inf
worst_ratio = 0.0
max_sector_err = 0.0
max_flat_err = 0.0
max_orbit_spread = 0.0
for m in range(8):
    mu = zeta ** m
    for name, Bl in make_cases(m):
        X = assemble(Bl, m)
        X *= 16 / np.linalg.norm(X)
        psi = full_from_X(X)
        sec = np.linalg.norm(apply_T(psi) - mu * psi)
        U = l4_construction(X, m)
        phi = full_from_X(U)
        sec = max(sec, np.linalg.norm(apply_T(phi) - mu * phi))
        max_sector_err = max(max_sector_err, sec)
        max_flat_err = max(max_flat_err,
                           np.abs(U @ U.conj().T - np.eye(256)).max(),
                           abs(np.linalg.norm(phi) - 1))
        ep, ef = errors(psi), errors(phi)
        eA = ep[(0, 2, 4, 6)]
        dist = np.linalg.norm(psi - phi)
        worst_dist = max(worst_dist, dist / eA)
        slack = max(ef[c] - ep[c] - 32 * dist for c in CUTS)
        slack2 = max(ef[c] - ep[c] - 32 * eA for c in CUTS)
        worst_cut_slack = max(worst_cut_slack, slack, slack2)
        ratio = max(ef.values()) / max(ep.values())
        worst_ratio = max(worst_ratio, ratio)
        # orbit invariance of e_C for a T-eigenvector (used in the remark)
        for c in CUTS:
            img = tuple(sorted(PI[s] for s in c))
            if 0 not in img:
                img = tuple(s for s in range(8) if s not in img)
            max_orbit_spread = max(max_orbit_spread, abs(ep[c] - ep[img]))
        print(f"m={m} {name:20s} eA={eA:.4e} |psi-phi|/eA={dist/eA:.4f} "
              f"E(psi)={max(ep.values()):.4e} E(phi)={max(ef.values()):.4e} "
              f"E(phi)/E(psi)={ratio:.3f} eA(phi)={ef[(0,2,4,6)]:.1e}")

print("max sector residual |T v - mu v|:", max_sector_err)
print("max flatness residual of U and unit-norm residual of phi:", max_flat_err)
print("max |psi-phi| / e_A(psi) (claim <= 1):", worst_dist)
print("max over cuts of e_C(phi)-e_C(psi)-32|psi-phi| and -32 e_A(psi) (claim <= 0):",
      worst_cut_slack)
print("max E(phi)/E(psi) (claim <= 33):", worst_ratio)
print("max |e_C - e_pi(C)| on sector vectors:", max_orbit_spread)

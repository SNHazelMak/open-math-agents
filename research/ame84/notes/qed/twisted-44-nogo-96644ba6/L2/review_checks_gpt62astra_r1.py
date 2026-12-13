"""Independent verifier checks for L2 (numerical, float64, fixed seed).

Builds T = D_0 D_1 P_pi directly on (C^4)^{x8} with the draft_1 convention
(content of site j moves to site pi(j)), and tests every step of L2:
T = R (x) R in the A|B ordering, dim H_j = 32, block-unitary flattenings give
flat unit eigenvectors, e_C invariance along pi-orbits and complements, and
e_C^2 = sum of |tr(U^dag P U Q^T)/256|^2 over mixed nonidentity pairs on the
twelve representatives.  Also re-derives the orbit census by a fresh method.
"""

from itertools import combinations, product

import numpy as np

rng = np.random.default_rng(20261212)
PI = {}
for cyc in ((0, 4, 2, 6), (1, 3, 7, 5)):
    PI.update(zip(cyc, cyc[1:] + cyc[:1]))
D = np.array([1.0, 1.0, -1.0, -1.0])
A, B = (0, 4, 2, 6), (1, 3, 7, 5)
ORDER = A + B
ZETA = np.exp(2j * np.pi / 8)
REPS = "0123 0124 0126 0127 0134 0135 0136 0145 0147 0235 0236 0367".split()


def apply_T(psi):
    t = psi.reshape((4,) * 8)
    t = np.moveaxis(t, list(range(8)), [PI[j] for j in range(8)])
    t = t * D[:, None, None, None, None, None, None, None]
    t = t * D[None, :, None, None, None, None, None, None]
    return t.reshape(-1)


def flatten_AB(psi):
    return np.transpose(psi.reshape((4,) * 8), ORDER).reshape(256, 256)


def unflatten_AB(F):
    t = F.reshape((4,) * 8)
    return np.transpose(t, np.argsort(ORDER)).reshape(-1)


def build_R():
    R = np.zeros((256, 256))
    for x in product(range(4), repeat=4):
        src = ((x[0] * 4 + x[1]) * 4 + x[2]) * 4 + x[3]
        y = (x[3], x[0], x[1], x[2])
        dst = ((y[0] * 4 + y[1]) * 4 + y[2]) * 4 + y[3]
        R[dst, src] = D[x[3]]
    return R


def rho(psi, C):
    rest = [s for s in range(8) if s not in C]
    M = np.transpose(psi.reshape((4,) * 8), list(C) + rest).reshape(256, 256)
    return M @ M.conj().T


def err(psi, C):
    return 16 * np.linalg.norm(rho(psi, C) - np.eye(256) / 256)


def haar(n):
    z = (rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))) / np.sqrt(2)
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / abs(np.diag(r)))


# two-qubit Paulis on a ququart (digit = 2*b1 + b0)
s1 = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
SIG = np.array([np.kron(a, b) for a in s1 for b in s1])  # 16 x 4 x 4, SIG[0] = I


def half_op(labels):
    """labels: dict position->site label (0..15) on a 4-site half."""
    M = np.array([[1.0 + 0j]])
    for p in range(4):
        M = np.kron(M, SIG[labels.get(p, 0)])
    return M


def mixed_sum(U, C):
    """Sum over nonidentity P on C cap A, Q on C cap B of |tr(U^dag P U Q^T)/256|^2,
    computed by explicit enumeration of the smaller side and explicit Pauli
    coefficients (einsum with site Paulis) on the other side."""
    alpha = [A.index(s) for s in C if s in A]
    beta = [B.index(s) for s in C if s in B]
    # tr(U^dag P U Q^T) = tr(P N_Q) with N_Q = U Q^T U^dag ; or = tr(Q^T M_P), M_P = U^dag P U
    if len(alpha) <= len(beta):
        small, big, mat = alpha, beta, lambda lab: U.conj().T @ half_op(lab) @ U
        transpose_big = True  # coefficient tr(M Q^T)
    else:
        small, big, mat = beta, alpha, lambda lab: U @ half_op(lab).T @ U.conj().T
        transpose_big = False  # coefficient tr(N P)
    total = 0.0
    onesided = 0.0
    for labs in product(range(16), repeat=len(small)):
        M = mat(dict(zip(small, labs))).reshape((4,) * 8)
        # partial trace over positions of the big half not in big
        keep = big
        drop = [p for p in range(4) if p not in keep]
        t = M
        for p in sorted(drop, reverse=True):
            t = np.trace(t, axis1=p, axis2=p + len(t.shape) // 2)
        k = len(keep)
        # t has axes (out keep..., in keep...) in increasing position order
        letters_o = "abcd"[:k]
        letters_i = "efgh"[:k]
        lab_l = "pqrs"[:k]
        if transpose_big:  # tr(M Q^T) = sum M_{oi} Q_{oi}
            ops = ",".join(f"{lab_l[n]}{letters_o[n]}{letters_i[n]}" for n in range(k))
        else:  # tr(N P) = sum N_{oi} P_{io}
            ops = ",".join(f"{lab_l[n]}{letters_i[n]}{letters_o[n]}" for n in range(k))
        expr = f"{letters_o}{letters_i},{ops}->{lab_l}"
        c = np.einsum(expr, t, *([SIG] * k)).reshape(-1) / 256
        if any(labs):
            total += np.sum(abs(c[1:]) ** 2)
            onesided += abs(c[0]) ** 2
        else:
            onesided += np.sum(abs(c[1:]) ** 2)
    return total, onesided


def main():
    out = []
    # 1. T = R (x) R in the A|B ordering
    R = build_R()
    assert np.allclose(R @ R.T, np.eye(256))
    psi = rng.normal(size=4**8) + 1j * rng.normal(size=4**8)
    lhs = flatten_AB(apply_T(psi))
    F = flatten_AB(psi)
    out.append(f"||F(T psi) - R F R^T|| = {np.linalg.norm(lhs - R @ F @ R.T):.2e}")
    R4 = np.linalg.matrix_power(R, 4)
    out.append(f"R^4 == D^x4: {np.allclose(R4, np.diag(np.kron(np.kron(D, D), np.kron(D, D))))};"
               f" R^8 == I: {np.allclose(R4 @ R4, np.eye(256))}")
    # 2. spectral blocks
    W = []
    for j in range(8):
        Pj = sum(ZETA ** (-j * k) * np.linalg.matrix_power(R, k) for k in range(8)) / 8
        w, v = np.linalg.eigh((Pj + Pj.conj().T) / 2)
        W.append(v[:, w > 0.5])
    out.append("dim H_j = " + str([w.shape[1] for w in W]))
    for m in (6, 2, 0, 1):
        mu = ZETA**m
        # 3. random block unitary flattening -> flat unit eigenvector
        U = sum(W[(j + m) % 8] @ haar(32) @ W[j].conj().T for j in range(8))
        psi = unflatten_AB(U / 16)
        out.append(f"m={m}: ||U U^dag - I|| = {np.linalg.norm(U @ U.conj().T - np.eye(256)):.1e},"
                   f" |psi| = {np.linalg.norm(psi):.12f},"
                   f" ||T psi - mu psi|| = {np.linalg.norm(apply_T(psi) - mu * psi):.1e},"
                   f" e_0246 = {err(psi, (0, 2, 4, 6)):.1e}")
        # converse: a flat eigenvector has unitary block-rule flattening
        Uback = 16 * flatten_AB(psi)
        blk = max(np.linalg.norm(W[(k + m) % 8].conj().T @ Uback @ W[j])
                  for j in range(8) for k in range(8) if (k + m) % 8 != (j + m) % 8)
        out.append(f"   off-block norm of recovered U = {blk:.1e}")
        # 4. orbit / complement invariance on all 35 cuts, flat and nonflat
        X = sum(W[(j + m) % 8] @ (rng.normal(size=(32, 32)) + 1j * rng.normal(size=(32, 32)))
                @ W[j].conj().T for j in range(8))
        phi = unflatten_AB(X)
        phi /= np.linalg.norm(phi)
        assert np.linalg.norm(apply_T(phi) - mu * phi) < 1e-10
        worst = 0.0
        for vec in (psi, phi):
            for rest in combinations(range(1, 8), 3):
                C = (0,) + rest
                Cc = tuple(s for s in range(8) if s not in C)
                piC = tuple(sorted(PI[s] for s in C))
                e = err(vec, C)
                worst = max(worst, abs(e - err(vec, Cc)), abs(e - err(vec, piC)))
        out.append(f"   max |e_C - e_(C^c)|, |e_C - e_(pi C)| over 35 cuts (flat & nonflat) = {worst:.1e}")
        # 5. Pauli identity on the twelve reps (explicit enumeration)
        if m in (6, 0):
            worst2 = worst1 = 0.0
            for rep in REPS:
                C = tuple(int(c) for c in rep)
                tot, one = mixed_sum(U, C)
                e2 = err(psi, C) ** 2
                worst2 = max(worst2, abs(tot - e2))
                worst1 = max(worst1, one)
                out.append(f"   {rep}: e_C^2 = {e2:.10f}  mixed sum = {tot:.10f}  one-sided sum = {one:.1e}")
            out.append(f"   max |e_C^2 - mixed sum| = {worst2:.1e}; max one-sided = {worst1:.1e}")
    # 6. fresh orbit census by Burnside and by union-find
    cuts = {frozenset(c) if 0 in c else frozenset(set(range(8)) - set(c))
            for c in combinations(range(8), 4)}
    def act(c):
        im = frozenset(PI[s] for s in c)
        return im if 0 in im else frozenset(set(range(8)) - im)
    orbits = []
    seen = set()
    for c in sorted(cuts, key=lambda s: sorted(s)):
        if c in seen:
            continue
        orb = [c]
        while act(orb[-1]) != c:
            orb.append(act(orb[-1]))
        seen.update(orb)
        orbits.append(orb)
    reps = sorted("".join(map(str, sorted(o[0]))) for o in orbits)
    def power(c, k):
        for _ in range(k):
            c = act(c)
        return c
    fix = [sum(1 for c in cuts if power(c, k) == c) for k in range(4)]
    out.append(f"cuts = {len(cuts)}, orbits = {len(orbits)}, Burnside = {sum(fix)}/4 (fixed counts {fix})")
    out.append("min-lex reps = " + " ".join(reps))
    out.append("reps match L2 list (+0246): " + str(sorted(REPS + ['0246']) == reps))
    print("\n".join(out))


if __name__ == "__main__":
    main()

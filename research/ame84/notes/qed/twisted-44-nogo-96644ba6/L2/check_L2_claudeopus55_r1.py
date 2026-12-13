"""Checks for lemma L2 (twisted (4,4) sector), prover claudeopus55, round 1.

Part 1 (computer-assisted exact, integer arithmetic only):
  * T = D_0 D_1 P_pi equals R (x) R in the ordered A|B split,
    A = (0,4,2,6), B = (1,3,7,5), R = D_{pos 0} P_{shift} on a half;
  * tr R^k = 0 for k = 1..7 (so dim H_j = 32);
  * full pi-orbit table on the 35 cuts, Burnside fixed-point counts,
    and the representative list of L2.
Part 2 (numerical sanity check only, float64): a random U in U_mu (mu=-i)
  gives a unit T-eigenvector with flat A|B cut; Pauli expectations match
  tr(U^+ P U Q^T)/256; one-sided Pauli expectations vanish; e_C^2 equals the
  sum of squared mixed expectations; e_C is constant on cut orbits.
"""

from itertools import combinations, product

import numpy as np

PI = (4, 3, 6, 7, 2, 1, 0, 5)  # PI[j] = pi(j); site j moves to pi(j)
SITES = frozenset(range(8))
A = (0, 4, 2, 6)
B = (1, 3, 7, 5)
REPS = ["0123", "0124", "0126", "0127", "0134", "0135", "0136", "0145",
        "0147", "0235", "0236", "0367"]


def digits8(x):
    return [(x >> (2 * (7 - j))) & 3 for j in range(8)]


def word8(d):
    return sum(d[j] << (2 * (7 - j)) for j in range(8))


def word4(d):
    return sum(d[k] << (2 * (3 - k)) for k in range(4))


def T_action(x):
    d = digits8(x)
    y = [0] * 8
    for j in range(8):
        y[PI[j]] = d[j]
    sign = (-1) ** ((y[0] >> 1) + (y[1] >> 1))
    return word8(y), sign


def R_action(u):
    d = [(u >> (2 * (3 - k))) & 3 for k in range(4)]
    v = [d[(k - 1) % 4] for k in range(4)]  # position k -> k+1
    return word4(v), (-1) ** (v[0] >> 1)


def ab_of(x):
    d = digits8(x)
    return word4([d[s] for s in A]), word4([d[s] for s in B])


def part1():
    # T = R (x) R
    for x in range(4 ** 8):
        y, s = T_action(x)
        a, b = ab_of(x)
        ra, sa = R_action(a)
        rb, sb = R_action(b)
        assert ab_of(y) == (ra, rb) and s == sa * sb, x
    print("exact: T|a,b> = R|a> (x) R|b> for all 65536 basis words")

    # traces of R^k
    traces = []
    for k in range(8):
        t = 0
        for u in range(256):
            v, s = u, 1
            for _ in range(k):
                v, s2 = R_action(v)
                s *= s2
            if v == u:
                t += s
        traces.append(t)
    assert traces == [256] + [0] * 7, traces
    print("exact: tr R^k for k=0..7:", traces, "=> dim H_j = 256/8 = 32")

    # cut orbits
    def cut(c):
        c = frozenset(c)
        return tuple(sorted(c if 0 in c else SITES - c))

    def img(c, g):
        return cut(g[j] for j in c)

    pi2 = tuple(PI[PI[j]] for j in range(8))
    pi3 = tuple(PI[pi2[j]] for j in range(8))
    cuts = sorted({cut(c) for c in combinations(range(8), 4)})
    assert len(cuts) == 35
    fix = [sum(img(c, g) == c for c in cuts)
           for g in (tuple(range(8)), PI, pi2, pi3)]
    print("exact: fixed cuts of id, pi, pi^2, pi^3:", fix,
          "Burnside orbits:", sum(fix) // 4)
    assert fix == [35, 3, 11, 3]
    seen, orbits = set(), []
    for c in cuts:
        if c in seen:
            continue
        orb, d = [], c
        while d not in orb:
            orb.append(d)
            d = img(d, PI)
        seen.update(orb)
        orbits.append(orb)
    s = lambda c: "".join(map(str, c))
    for orb in orbits:
        print("orbit (size %d): %s" % (len(orb), " -> ".join(s(c) for c in orb)))
    reps = sorted(s(o[0]) for o in orbits)
    assert reps == sorted(REPS + ["0246"]), reps
    print("exact: orbit minima = L2 list + 0246 (13 orbits, all 35 cuts)")
    return orbits


# ------------------------------------------------------------- numerics
PAULI1 = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]),
          np.array([[1, 0], [0, -1]])]
PAULI2 = [np.kron(p, q).astype(complex) for p in PAULI1 for q in PAULI1]


def half_string(labels):
    m = np.ones((1, 1), complex)
    for l in labels:
        m = np.kron(m, PAULI2[l])
    return m


def rdm(psi8, C):
    rest = [j for j in range(8) if j not in C]
    M = np.transpose(psi8, list(C) + rest).reshape(256, 256)
    return M @ M.conj().T


def pauli_coeffs(rho):
    """c[s_0..s_3] = tr(rho S), S = PAULI2[s_0] (x) ... (x) PAULI2[s_3]."""
    t = rho.reshape([4] * 8)
    P = np.array(PAULI2)  # (16,4,4); tr(rho S) = sum rho[i,j] S[j,i]
    for k in range(4):
        # contract row index k (axis k) and column index k (axis 4) with S[:, col, row]
        t = np.tensordot(t, P, axes=([k, 4], [2, 1]))  # appends new axis at end
        # move the new Pauli axis to position k; remaining col axes shift
        t = np.moveaxis(t, -1, k)
    return t.reshape(16, 16, 16, 16)


def part2(orbits, seed=20261212):
    rng = np.random.default_rng(seed)
    R = np.zeros((256, 256))
    for u in range(256):
        v, s = R_action(u)
        R[v, u] = s
    zeta = np.exp(2j * np.pi / 8)
    Rk = [np.linalg.matrix_power(R, k) for k in range(8)]
    W = []
    for j in range(8):
        Pj = sum(zeta ** (-j * k) * Rk[k] for k in range(8)) / 8
        u, sv, _ = np.linalg.svd(Pj)
        assert np.sum(sv > 0.5) == 32
        W.append(u[:, :32])
    m = 6  # mu = zeta^6 = -i
    U = np.zeros((256, 256), complex)
    for j in range(8):
        g = rng.normal(size=(32, 32)) + 1j * rng.normal(size=(32, 32))
        q, _ = np.linalg.qr(g)
        U += W[(j + m) % 8] @ q @ W[j].conj().T
    assert np.allclose(U @ U.conj().T, np.eye(256))
    psi = np.zeros(4 ** 8, complex)
    for x in range(4 ** 8):
        a, b = ab_of(x)
        psi[x] = U[a, b] / 16
    Tpsi = np.zeros_like(psi)
    for x in range(4 ** 8):
        y, s = T_action(x)
        Tpsi[y] += s * psi[x]
    print("numerical: |psi| =", np.linalg.norm(psi),
          " |T psi + i psi| =", np.linalg.norm(Tpsi + 1j * psi))
    psi8 = psi.reshape([4] * 8)

    errs, worst_one_sided, worst_parseval, worst_trace = {}, 0.0, 0.0, 0.0
    for C in combinations(range(8), 4):
        rho = rdm(psi8, C)
        e2 = 256 * np.linalg.norm(rho - np.eye(256) / 256) ** 2
        errs[C] = np.sqrt(e2)
        c = pauli_coeffs(rho)
        inA = [k for k, s in enumerate(C) if s in A]
        inB = [k for k, s in enumerate(C) if s in B]
        mixed = 0.0
        for idx in product(range(16), repeat=4):
            if idx == (0, 0, 0, 0):
                continue
            nzA = any(idx[k] for k in inA)
            nzB = any(idx[k] for k in inB)
            val = c[idx]
            if nzA and nzB:
                mixed += abs(val) ** 2
            else:
                worst_one_sided = max(worst_one_sided, abs(val))
        worst_parseval = max(worst_parseval, abs(mixed - e2))
        # sample mixed pairs against the trace formula
        if inA and inB:
            for _ in range(5):
                idx = [0] * 4
                while not (any(idx[k] for k in inA) and any(idx[k] for k in inB)):
                    idx = list(rng.integers(0, 16, size=4))
                lp = [0] * 4
                lq = [0] * 4
                for k, s in enumerate(C):
                    if s in A:
                        lp[A.index(s)] = idx[k]
                    else:
                        lq[B.index(s)] = idx[k]
                P, Q = half_string(lp), half_string(lq)
                tr = np.trace(U.conj().T @ P @ U @ Q.T) / 256
                worst_trace = max(worst_trace, abs(tr - c[tuple(idx)]))
    print("numerical: max |one-sided nonidentity expectation| =", worst_one_sided)
    print("numerical: max |e_C^2 - sum mixed <S>^2| =", worst_parseval)
    print("numerical: max |<P(x)Q> - tr(U^+ P U Q^T)/256| (sampled) =", worst_trace)
    comp = max(abs(errs[C] - errs[tuple(sorted(SITES - set(C)))]) for C in errs)
    print("numerical: max |e_C - e_complement| =", comp)
    spread = 0.0
    for orb in orbits:
        vals = [errs[c] for c in orb]
        spread = max(spread, max(vals) - min(vals))
    print("numerical: max spread of e_C within a pi-orbit =", spread)
    print("numerical: e_{0246} =", errs[(0, 2, 4, 6)],
          " min/max e_C over other cuts:",
          min(v for C, v in errs.items() if set(C) not in (set(A), set(B))),
          max(errs.values()))


if __name__ == "__main__":
    orbits = part1()
    part2(orbits)

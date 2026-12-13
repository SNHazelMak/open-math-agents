"""Independent reviewer checks for L3/proof_gpt62astra_r1.md.

(a) Rebuild each of the 12 graph witnesses as a literal 4^8 tensor, conjugate
    the signed-Pauli twist to the literal D by local K's, apply the literal
    T = D_0 D_1 P_pi (digit at site j moves to site pi(j)), and compute all
    35 cut errors e_C = 16 ||rho_C - I/256||_F in floating point.
(b) Numerical sanity checks of the two-logical-qubit lemma (J orthogonal,
    some maximal commuting subgroup with all |<P>| >= 1/3; optimal example).
Only the graph decoder and the claimed twist data are taken from the proof's
verifier; everything else is recomputed here.
"""
from itertools import combinations, product
import numpy as np
from transport_verify_r1 import SINGLES, PAIRS, LABELS, matrix, twist, graph_phases

PI = {0: 4, 4: 2, 2: 6, 6: 0, 1: 3, 3: 7, 7: 5, 5: 1}
D = np.diag([1, 1, -1, -1]).astype(complex)
X = np.array([[0, 1], [1, 0]], complex)
Z = np.diag([1, -1]).astype(complex)
I2 = np.eye(2)


def apply_site(psi, op, s):
    psi = np.tensordot(op, psi, axes=([1], [s]))
    return np.moveaxis(psi, 0, s)


def T_literal(psi):
    # (P psi)[y] = psi[x] with y_{pi(j)} = x_j, i.e. new axis pi(j) = old axis j
    axes = [None]*8
    for j in range(8):
        axes[PI[j]] = j
    out = np.transpose(psi, axes)
    return apply_site(apply_site(out, D, 0), D, 1)


def cut_orbit(C):
    def canon(S):
        S = frozenset(S)
        return tuple(sorted(S if 0 in S else set(range(8)) - S))
    c, orb = canon(C), set()
    while c not in orb:
        orb.add(c)
        c = canon(PI[j] for j in c)
    return ''.join(map(str, min(orb)))


def pauli2(g, h):
    # site op on two qubits; qubit p is bit p of the digit d = b0 + 2 b1
    ops = []
    for p in range(2):
        ops.append(np.linalg.matrix_power(X, (g >> p) & 1) @ np.linalg.matrix_power(Z, (h >> p) & 1))
    M = np.kron(ops[1], ops[0])  # digit d = b0 + 2*b1 -> kron(qubit1, qubit0)
    t = bin(g & h).count('1') % 2
    return (1j**t) * M


def build(code, power):
    rows = matrix(code)
    q = graph_phases(rows)
    ga, gb, ha, hb, v, adjust = twist(rows, q, power)
    x = np.arange(65536)
    vx = np.array([bin(v & k).count('1') & 1 for k in range(65536)])
    amp = ((-1.0) ** ((np.frombuffer(bytes(q), np.uint8) + vx) % 2)) / 256
    psi = np.zeros((4,)*8, complex)
    digits = [((x >> (2*k)) & 1) + 2*((x >> (2*k+1)) & 1) for k in range(8)]
    idx = [None]*8
    for k in range(8):
        idx[LABELS[k]] = digits[k]
    psi[tuple(idx)] = amp
    PA = ((1j)**adjust) * pauli2(ga, ha)
    PB = pauli2(gb, hb)
    mu = 1j**power
    # literal check of the signed-Pauli twist equation before conjugation
    axes = [None]*8
    for j in range(8):
        axes[PI[j]] = j
    t0 = apply_site(apply_site(np.transpose(psi, axes), PA, 0), PB, 1)
    res0 = np.abs(t0 - mu*psi).max()
    Ks = []
    for P in (PA, PB):
        assert np.allclose(P, P.conj().T) and np.allclose(P @ P, np.eye(4))
        w, V = np.linalg.eigh(P)
        assert np.allclose(w, [-1, -1, 1, 1])
        K = V[:, [2, 3, 0, 1]].conj().T
        assert np.allclose(K @ P @ K.conj().T, D)
        Ks.append(K)
    phi = psi
    for s in range(8):
        phi = apply_site(phi, Ks[0] if s in (0, 4, 2, 6) else Ks[1], s)
    res = np.abs(T_literal(phi) - mu*phi).max()
    errs = {}
    for C in combinations(range(8), 4):
        if 0 not in C:
            continue
        rest = [s for s in range(8) if s not in C]
        M = np.transpose(phi, list(C) + rest).reshape(256, 256)
        rho = M @ M.conj().T
        errs[''.join(map(str, C))] = 16*np.linalg.norm(rho - np.eye(256)/256)
    return res0, res, errs


def part_a():
    cases = {(c,): b for c, b in SINGLES.items()} | PAIRS
    worst = 0
    for bad, code in cases.items():
        for power in (3, 0):
            res0, res, errs = build(code, power)
            nonflat = {C: round(e, 9) for C, e in errs.items() if e > 1e-9}
            orbits = sorted({cut_orbit(tuple(map(int, C))) for C in nonflat})
            assert orbits == sorted(bad), (bad, orbits)
            assert '0246' not in nonflat and len(errs) == 35
            worst = max(worst, res0, res)
            print(f"mu=i^{power} bad={','.join(bad)} pauli-twist resid={res0:.1e} "
                  f"literal-T resid={res:.1e} nonflat={nonflat}")
    print("max eigen-residual", worst)


def J_of(psi):
    s = [X, np.array([[0, -1j], [1j, 0]]), Z]
    rho = np.outer(psi, psi.conj())
    a = np.array([np.trace(rho @ np.kron(si, I2)).real for si in s])
    b = np.array([np.trace(rho @ np.kron(I2, si)).real for si in s])
    C = np.array([[np.trace(rho @ np.kron(si, sj)).real for sj in s] for si in s])
    def cross(v):
        return np.array([[0, -v[2], v[1]], [v[2], 0, -v[0]], [-v[1], v[0], 0]])
    return a, b, C, np.block([[cross(a), C], [-C.T, cross(b)]])


def best_subgroup(a, b, C):
    vals = []
    for i, j in product(range(3), repeat=2):
        vals.append(min(abs(C[i, j]), abs(a[i]), abs(b[j])))
    for tau in [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]:
        vals.append(min(abs(C[i, tau[i]]) for i in range(3)))
    return max(vals)  # these 15 are all maximal commuting subgroups


def part_b():
    rng = np.random.default_rng(1)
    worst_orth, worst = 0, 1
    for _ in range(20000):
        psi = rng.normal(size=4) + 1j*rng.normal(size=4)
        psi /= np.linalg.norm(psi)
        a, b, C, J = J_of(psi)
        worst_orth = max(worst_orth, np.abs(J.T @ J - np.eye(6)).max())
        worst = min(worst, best_subgroup(a, b, C))
    u = np.array([np.cos(np.arccos(1/np.sqrt(3))/2),
                  np.exp(1j*np.pi/4)*np.sin(np.arccos(1/np.sqrt(3))/2)])
    a, b, C, J = J_of(np.kron(u, u))
    print("J orthogonality max error (20000 random states):", worst_orth)
    print("min over samples of best subgroup min |<P>|:", worst, ">= 1/3:", worst >= 1/3 - 1e-12)
    print("optimal example a,b,C:", np.round(a, 6), np.round(b, 6), np.round(C, 6).tolist(),
          "best:", best_subgroup(a, b, C))


if __name__ == '__main__':
    part_a()
    part_b()

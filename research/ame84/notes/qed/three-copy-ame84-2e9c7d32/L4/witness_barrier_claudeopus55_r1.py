"""L4 (claudeopus55, round 1): exact witness barrier for the sector-supported lift.

COMPUTER-ASSISTED EXACT.  Integer / Gaussian-integer arithmetic only (no floating
point in any asserted check).

Data used (treated as data only): the twelve archived graph records SINGLES/PAIRS
and the record decoder `matrix`, `graph_phases`, `twist` in
../../twisted-44-nogo-96644ba6/L3/transport_verify_r1.py.  Everything asserted
below is re-checked here from the explicit +-1 vectors with our own literal T.

Checks:
  1. Literal T = D_0 D_1 P_pi (destination convention, pi = (0 4 2 6)(1 3 7 5)):
     T^4 = D^{(x)8}, T^8 = I on an integer test vector, and T is a signed
     permutation (so real orthogonal).
  2. For each record, phi(x) = (-1)^(q(x)+v.x) (entries +-1, physical order) and
     two signed Hermitian two-qubit Paulis P_A, P_B with
         (P_A)_0 (P_B)_1 P_pi phi = -i phi     (exact).
     P_A, P_B square to I and are traceless (exact), so K_X P_X K_X^dag = D for
     some unitary K_X; then K_A^{(x)4} (x) K_B^{(x)4} phi / 256 lies in
     V = ker(T + iI) and has the same cut spectra (proof in the .md file).
  3. Exact flatness pattern of phi: for every subset A of size <= 4,
     M_A M_A^T = 4^(8-|A|) I  (M_A = flattening with rows A, entries +-1).
  4. Orbit bookkeeping: the 35 balanced cuts form 13 pi-orbits; the normalizer
     N of <pi> in S_8 (order 64) permutes them; for every g in N the relabelled
     vector is again (up to a diagonal D-gauge and possibly complex conjugation)
     a unit vector of V, so the images of the failure sets are failure sets of
     witnesses too.  We list all inclusion-minimal orbit sets hitting every
     failure set of every image.
"""
from itertools import combinations, permutations, product
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
L3 = HERE.parents[1] / "twisted-44-nogo-96644ba6" / "L3"
sys.path.insert(0, str(L3))
import transport_verify_r1 as tv  # noqa: E402  (record decoder = data)

SHAPE = (4,) * 8
PI = {0: 4, 4: 2, 2: 6, 6: 0, 1: 3, 3: 7, 7: 5, 5: 1}
DIAG = np.array([1, 1, -1, -1], dtype=np.int64)
SITES = frozenset(range(8))


# ---------------------------------------------------------------- literal T
def P_pi(t):
    """(P_pi phi)(y) = phi(x) with y_{pi(s)} = x_s: axis s moves to axis pi(s)."""
    return np.moveaxis(t, list(range(8)), [PI[s] for s in range(8)])


def on_site(t, M, s):
    return np.moveaxis(np.tensordot(M, t, axes=([1], [s])), 0, s)


def T(t):
    u = P_pi(t)
    u = on_site(u, np.diag(DIAG), 0)
    return on_site(u, np.diag(DIAG), 1)


def check_T():
    rng = np.random.default_rng(84)
    v = rng.integers(-5, 6, size=SHAPE).astype(np.int64)
    w = v.copy()
    pw = []
    for _ in range(8):
        w = T(w)
        pw.append(w)
    D8 = v.copy()
    for s in range(8):
        D8 = on_site(D8, np.diag(DIAG), s)
    assert np.array_equal(pw[3], D8), "T^4 != D^(x)8"
    assert np.array_equal(pw[7], v), "T^8 != I"
    assert not np.array_equal(pw[0], v)
    # signed permutation: T maps basis vectors to +-basis vectors
    e = np.zeros(SHAPE, dtype=np.int64)
    e[(1, 2, 3, 0, 1, 2, 3, 0)] = 1
    te = T(e)
    assert np.count_nonzero(te) == 1 and abs(te.sum()) == 1
    print("literal T: T^4 = D^(x)8, T^8 = I (exact on an integer vector); signed permutation")


# ------------------------------------------------------------- witnesses
ONE = [np.array([[1, 0], [0, 1]]), np.array([[0, 1], [1, 0]]),
       np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]])]
PAULIS = [np.kron(a, b) for a in ONE for b in ONE][1:]


def graph_vector(bits):
    rows = tv.matrix(bits)
    q = tv.graph_phases(rows)
    v = tv.twist(rows, q, 3)[4]
    x = np.arange(65536)
    par = np.array([bin(i).count("1") & 1 for i in range(65536)])
    amp = 1 - 2 * (np.frombuffer(bytes(q), np.uint8).astype(np.int64) ^ par[x & v])
    idx = np.zeros(65536, dtype=np.int64)
    for k in range(8):
        idx += ((x >> (2 * k)) & 3) * 4 ** (7 - tv.LABELS[k])
    phi = np.zeros(65536, dtype=np.int64)
    phi[idx] = amp
    assert np.all(np.abs(phi) == 1)
    return phi.reshape(SHAPE)


def find_twist(phi):
    pp = P_pi(phi).astype(complex)
    target = -1j * phi
    for (ia, PA), (ib, PB), sa in product(enumerate(PAULIS), enumerate(PAULIS), (1, -1)):
        out = on_site(on_site(pp, sa * PA, 0), PB, 1)
        # all quantities are Gaussian integers of modulus <= 1: exact comparison
        if np.array_equal(out, target):
            P1, P2 = sa * PA, PB
            for P in (P1, P2):
                assert np.array_equal(P @ P, np.eye(4)) and P.trace() == 0
                assert np.array_equal(P.conj().T, P)
            return ia, sa, ib
    return None


def flat(phi, A):
    A = sorted(A)
    rest = [s for s in range(8) if s not in A]
    M = np.transpose(phi, A + rest).reshape(4 ** len(A), -1)
    G = M @ M.T  # integer, phi real
    return np.array_equal(G, 4 ** (8 - len(A)) * np.eye(4 ** len(A), dtype=np.int64))


def rep(cut):
    cut = frozenset(cut)
    return "".join(map(str, sorted(cut if 0 in cut else SITES - cut)))


def orbit_rep(cut):
    best = []
    c = frozenset(cut)
    for _ in range(4):
        best.append(rep(c))
        c = frozenset(PI[s] for s in c)
    return min(best)


def main():
    check_T()
    cuts = [frozenset(c) for c in combinations(range(8), 4) if 0 in c]
    orbits = sorted({orbit_rep(c) for c in cuts})
    assert len(cuts) == 35 and len(orbits) == 13
    cases = {(c,): b for c, b in tv.SINGLES.items()} | tv.PAIRS
    fail_sets = []
    for bad, bits in cases.items():
        phi = graph_vector(bits)
        tw = find_twist(phi)
        assert tw is not None, bad
        small_ok = all(flat(phi, A) for k in range(1, 4) for A in combinations(range(8), k))
        bad_cuts = [c for c in cuts if not flat(phi, c)]
        failing = sorted(rep(c) for c in bad_cuts)
        forb = sorted({orbit_rep(c) for c in bad_cuts})
        assert small_ok and tuple(forb) == tuple(sorted(bad))
        # whole orbits fail together (T is a local unitary times P_pi)
        assert all(orbit_rep(c) not in forb for c in cuts if rep(c) not in failing)
        print(f"witness {'+'.join(bad)}: twist (Pauli A idx, sign, Pauli B idx) = {tw}; "
              f"all |A|<=3 flat; failing cuts {failing}; cycle cut 0246 flat")
        fail_sets.append(frozenset(forb))

    # normalizer of <pi> in S_8
    pi_perm = tuple(PI[s] for s in range(8))
    inv = tuple(sorted(range(8), key=lambda s: pi_perm[s]))
    N = []
    for g in permutations(range(8)):
        conj = tuple(g[pi_perm[g.index(s)]] for s in range(8))  # g pi g^-1
        if conj in (pi_perm, inv):
            N.append(g)
    assert len(N) == 64
    images = set()
    for g in N:
        for fs in fail_sets:
            img = set()
            for o in fs:
                for c in cuts:
                    if orbit_rep(c) == o:
                        img.add(orbit_rep(frozenset(g[s] for s in c)))
            images.add(frozenset(img))
    print(f"normalizer order {len(N)}; distinct image failure sets {len(images)}:",
          sorted(sorted(s) for s in images))
    mixed = [o for o in orbits if o != "0246"]
    hits = []
    for k in range(len(mixed) + 1):
        for sub in combinations(mixed, k):
            S = frozenset(sub)
            if all(S & f for f in images) and not any(h <= S for h in hits):
                hits.append(S)
    print("inclusion-minimal orbit sets meeting every (image) failure set:")
    for h in hits:
        print(" ", len(h), ",".join(sorted(h)), " omitted:", ",".join(sorted(set(mixed) - h)))
    forced = frozenset.intersection(*hits)
    print("orbits in every hitting set (forced):", ",".join(sorted(forced)))


if __name__ == "__main__":
    main()

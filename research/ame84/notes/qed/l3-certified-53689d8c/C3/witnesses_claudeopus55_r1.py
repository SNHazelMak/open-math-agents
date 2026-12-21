"""Literal-sector versions of the twelve graph witnesses of L3/transport_verify_r1.py.

COMPUTER-ASSISTED EXACT up to the final local-unitary step:
  * the graph vector phi(x) = (-1)^(q(x) + v.x) is built from the archived 30/8-bit records
    with the twist shift v found by `twist(rows, q, 3)` (character i^3 = -i);
  * we search all pairs of signed Hermitian two-qubit Paulis (P_A, P_B) and verify, with
    integer arithmetic, (P_A)_0 (P_B)_1 Pi phi = -i phi, where Pi is the literal site
    permutation of T (no D);
  * K_X diagonalises P_X with K P K^dag = D = diag(1,1,-1,-1) (numerical, unitary);
    K_A^{(x)4} (x) K_B^{(x)4} commutes with Pi and maps the graph twist to the literal T, so the
    rotated vector lies in V_{-i} and has the same cut spectra (local unitary).
We then check numerically: T psi = -i psi, flat set of reps, and unitarity of the blocks.
Saves the 12 witness block arrays to witnesses_claudeopus55_r1.npz (8 x 32 x 32 each).
"""
import sys
from itertools import product
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
L3 = HERE.parents[1] / "twisted-44-nogo-96644ba6" / "L3"
sys.path.insert(0, str(L3))
import transport_verify_r1 as tv  # noqa: E402

from c3_common_claudeopus55_r1 import (PI, SHAPE, TESTS, T_physical, U_from_blocks, U_from_psi,
                                        blocks_from_U, cut_errors_sq)

LABELS = tv.LABELS
I2 = np.eye(2)
PX = np.array([[0, 1], [1, 0]])
PY = np.array([[0, -1j], [1j, 0]])
PZ = np.diag([1, -1])
ONE = [I2, PX, PY, PZ]
PAULIS = [np.kron(a, b) for a in ONE for b in ONE][1:]


def graph_vector(bits):
    rows = tv.matrix(bits)
    q = tv.graph_phases(rows)
    ga, gb, hA, hB, v, adj = tv.twist(rows, q, 3)
    x = np.arange(65536)
    par = np.array([bin(i).count("1") & 1 for i in range(65536)])
    amp = (-1.0) ** (np.frombuffer(bytes(q), np.uint8) ^ par[x & v])
    # physical tensor: site LABELS[k] carries digit (x >> 2k) & 3
    digits = [(x >> (2 * k)) & 3 for k in range(8)]
    idx = np.zeros(65536, dtype=np.int64)
    for k in range(8):
        idx += digits[k] * 4 ** (7 - LABELS[k])
    psi = np.zeros(65536)
    psi[idx] = amp
    return psi, rows


def permute_only(psi):
    d = np.indices(SHAPE).reshape(8, -1)
    y = np.empty_like(d)
    for j in range(8):
        y[PI[j]] = d[j]
    out = np.zeros_like(psi, dtype=complex)
    out[np.ravel_multi_index(y, SHAPE)] = psi
    return out


def on_site(psi, P, s):
    t = np.tensordot(P, psi.reshape(SHAPE), axes=([1], [s]))
    return np.moveaxis(t, 0, s).reshape(-1)


def find_twist(psi):
    pp = permute_only(psi)
    found = []
    for (ia, PA), (ib, PB), sa, sb in product(enumerate(PAULIS), enumerate(PAULIS), (1, -1), (1, -1)):
        if sa == -1 and sb == -1:
            continue  # same operator as (+,+)
        out = on_site(on_site(pp, sa * PA, 0), sb * PB, 1)
        # entries are Gaussian integers of modulus <= 1: exact comparison
        if np.array_equal(np.rint(out.real), out.real) and np.array_equal(out, -1j * psi):
            found.append((sa * PA, sb * PB, (ia, sa, ib, sb)))
    return found


def to_D(P):
    lam, V = np.linalg.eigh(P)
    order = np.argsort(-lam)
    V = V[:, order]
    assert np.allclose(lam[order], [1, 1, -1, -1])
    K = V.conj().T
    assert np.allclose(K @ P @ K.conj().T, np.diag([1, 1, -1, -1]))
    return K


def main():
    cases = {(c,): b for c, b in tv.SINGLES.items()} | tv.PAIRS
    out = {}
    for bad, bits in cases.items():
        psi, _ = graph_vector(bits)
        tw = find_twist(psi)
        assert tw, bad
        PA, PB, lab = tw[0]
        KA, KB = to_D(PA), to_D(PB)
        t = psi.reshape(SHAPE).astype(complex)
        for s in (0, 4, 2, 6):
            t = np.moveaxis(np.tensordot(KA, t, axes=([1], [s])), 0, s)
        for s in (1, 3, 7, 5):
            t = np.moveaxis(np.tensordot(KB, t, axes=([1], [s])), 0, s)
        lit = t.reshape(-1) / np.linalg.norm(t)
        err_T = np.linalg.norm(T_physical(lit) + 1j * lit)
        e = dict(zip(TESTS, cut_errors_sq(lit, TESTS)))
        e0 = cut_errors_sq(lit, ["0246"])[0]
        U = U_from_psi(lit) * 16
        W = blocks_from_U(U)
        werr = max(np.linalg.norm(w.conj().T @ w - np.eye(32)) for w in W)
        rec = np.linalg.norm(U_from_blocks(W) - U)
        nonflat = sorted(c for c in TESTS if e[c] > 1e-10)
        print(f"witness failing {','.join(bad)}: {len(tw)} twist Pauli pairs (first {lab}); "
              f"|T psi + i psi| = {err_T:.1e}; e_0246^2 = {e0:.1e}; block unitarity err {werr:.1e}; "
              f"reconstruction {rec:.1e}; nonflat reps {nonflat} with e^2 {[round(e[c], 6) for c in nonflat]}")
        assert nonflat == sorted(bad)
        out["+".join(bad)] = np.array(W)
    np.savez(HERE / "witnesses_claudeopus55_r1.npz", **out)
    print("saved", len(out), "literal witnesses")


if __name__ == "__main__":
    main()

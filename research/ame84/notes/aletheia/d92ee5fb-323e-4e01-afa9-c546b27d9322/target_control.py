"""Verify the reduced Pauli equations on a 34/35-flat target-size control.

The graph record is a lead. Its graph-basis phase and physical twist are
checked here rather than assuming it solves any equations. No float algebra.
"""
from itertools import combinations

import numpy as np

from pauli_rows import COUNT, LABELS, TESTS, census, cut_rows, rotate, to_cut


def graph():
    code = "000001100001010001110101101101"
    mat = [0]*16
    for i, j in combinations(range(16), 2):
        a, p = divmod(i, 2)
        b, q = divmod(j, 2)
        d = (b-a) % 4
        if a == b:
            continue
        if a//4 != b//4:
            ix = 14+4*d+2*p+q
        elif d == 2:
            ix = 7*(a//4)+4+p+q
        else:
            ix = 7*(a//4)+(2*p+q if d == 1 else 2*q+p)
        if code[ix] == "1":
            mat[i] |= 1 << j
            mat[j] |= 1 << i
    return mat


def physical_to_graph(x, z):
    # Unsigned Clifford coordinates; the low bit of each pair is called low.
    # A: SWAP, H_low.
    xa = ((x & 0x55) << 1) | ((x & 0xAA) >> 1)
    za = ((z & 0x55) << 1) | ((z & 0xAA) >> 1)
    xa, za = ((xa & 0xAA) | (za & 0x55)), ((za & 0xAA) | (xa & 0x55))
    # B: CNOT low -> high, then H_low followed by S_low.
    xb, zb = x & 0xFF00, z & 0xFF00
    xb ^= (xb & 0x5500) << 1
    zb ^= (zb & 0xAA00) >> 1
    xb, zb = (xb & 0xAA00) | (zb & 0x5500), (zb & 0xAA00) | (xb & 0x5500)
    zb ^= xb & 0x5500
    return xa | xb, za | zb


def main():
    mat = graph()
    w = np.arange(65536, dtype=np.uint32)
    # Graph vector phase (-1)^(quadratic + v dot x).
    v = 13076
    exponent = COUNT[w & v].copy()
    ax = np.zeros(65536, np.uint32)
    for i, row in enumerate(mat):
        ax |= ((COUNT[w & row].astype(np.uint32) & 1) << i)
        exponent += ((w >> i) & 1).astype(np.int16)*COUNT[w & row & ((1 << i)-1)]
    y = rotate(w)
    g, h = 0x0101, 0x0300
    # P_A = X_low, P_B = Y_low Z_high: product factor i.
    assert np.all((1 + 2*(COUNT[y & h]+exponent-exponent[y ^ g])) % 4 == 3)
    def failing(rows):
        x, z = physical_to_graph(rows & 65535, rows >> 16)
        return rows[ax[x] == z]
    all_rows = census(False)
    fail = failing(all_rows)
    print("nonzero reduced rows for the 34/35 target witness:", len(fail))
    assert len(fail) > 0
    for t in TESTS:
        rows, _ = cut_rows(to_cut(t))
        bad = failing(rows)
        print("control", t, "nonzero representative forms:", len(bad))
        assert bool(len(bad)) == (t == "0127")
    # Direct physical graph cross ranks for all balanced cuts, independent
    # of the Pauli reduction and invariant under the two local Cliffords.
    badcuts = []
    for side in combinations(range(8), 4):
        if 0 not in side:
            continue
        m = sum(3 << (2*LABELS.index(j)) for j in side)
        pivots = {}
        for i in range(16):
            if m >> i & 1:
                a = mat[i] & ~m
                while a and a.bit_length() in pivots:
                    a ^= pivots[a.bit_length()]
                if a:
                    pivots[a.bit_length()] = a
        if len(pivots) != 8:
            badcuts.append((side, len(pivots)))
    assert badcuts == [((0, 1, 2, 7), 4)]
    print("direct cross ranks: 34 rank 8, 0127 rank 4; squared defects 0 and 15")
    # Local-Clifford check on the two physical D's (unsigned symplectic action).
    assert physical_to_graph(0, 0x0202) == (g, h)


if __name__ == "__main__":
    main()

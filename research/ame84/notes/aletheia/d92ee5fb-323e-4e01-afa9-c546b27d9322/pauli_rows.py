"""Exact signed-orbit reduction of the full mixed equations. No state ansatz.

Run normally for the census; --emit writes a sorted uint32 NumPy vector here.
Packing: low 16 bits x, high 16 bits z, two bits per site, LS site first in
LABELS order. Row for w is the expectation of the Hermitian Pauli (x,z).
"""
import argparse
from itertools import combinations
from pathlib import Path

import numpy as np

LABELS = (0, 4, 2, 6, 1, 3, 7, 5)
TESTS = ("0123", "0124", "0126", "0127", "0134", "0135",
         "0136", "0145", "0147", "0235", "0236", "0367")
G = 0xAAAA  # Z on the most significant qubit of every ququart
COUNT = np.array([i.bit_count() for i in range(65536)], dtype=np.int16)


def rotate(x):
    return ((x & 0x3F3F) << 2) | ((x & 0xC0C0) >> 6)


def to_cut(c):
    return sum(1 << LABELS.index(int(i)) for i in c)


def spread(c):
    """All two-bit masks supported on c."""
    shifts = [2*i for i in range(8) if c >> i & 1]
    b = np.arange(4**len(shifts), dtype=np.uint32)
    return sum(((b >> (2*j)) & 3) << s for j, s in enumerate(shifts))


def one_side(x, z):
    return (((x | z) & 255) == 0) | (((x | z) >> 8) == 0)


def cut_rows(c):
    b = spread(c)
    x, z = np.broadcast_arrays(b[:, None], b[None, :])
    mixed = ~one_side(x, z)
    raw = mixed.sum().item()
    keep = mixed & ((COUNT[x & G] & 1) == 0)
    x, z = x[keep], z[keep]
    commuting = len(x)
    keep = ~one_side(x, z ^ G)
    x, z = x[keep], z[keep]
    n = len(x)
    key = np.full(n, 0xFFFFFFFF, dtype=np.uint32)
    neg = np.zeros(n, dtype=bool)
    killed = np.zeros(n, dtype=bool)
    s = np.zeros(n, dtype=bool)
    for _ in range(4):
        # i^(pop(x&z)-pop(x&(z^G))) = (-1)^(pop(x&z&G)-pop(x&G)/2).
        flip = ((COUNT[x & z & G] - COUNT[x & G] // 2) & 1).astype(bool)
        for zz, sg in ((z, s), (z ^ G, s ^ flip)):
            k = (zz << 16) | x
            less = k < key
            killed = np.where(less, False, killed | ((k == key) & (sg != neg)))
            neg = np.where(less, sg, neg)
            key = np.minimum(k, key)
        x, z = rotate(x), rotate(z)
        s = s ^ ((COUNT[x & 0x0202] & 1).astype(bool))
    assert not np.any(s)
    return np.unique(key[~killed]), (raw, commuting, n, n - killed.sum().item())


def census(emit):
    both = []
    stats = []
    for test in TESTS:
        c = to_cut(test)
        t = [cut_rows(c ^ mask) for mask in (0, 255)]
        both.extend(row for row, _ in t)
        stats.append(t[0][1])
        print(test, "oriented/complement rows", *(len(row) for row, _ in t))
    allrows = np.unique(np.concatenate(both))
    membership = np.zeros(len(allrows), np.uint32)
    for j, row in enumerate(both):
        membership[np.searchsorted(allrows, row)] |= 1 << j
    labels, multiplicities = np.unique(membership, return_counts=True)
    sizes = []
    for orient in range(4096):
        mask = sum(1 << (2*i + ((orient >> i) & 1)) for i in range(12))
        sizes.append(int(multiplicities[(labels & mask) != 0].sum()))
    best = sizes.index(min(sizes))
    rows = np.unique(np.concatenate([both[2*i + ((best >> i) & 1)] for i in range(12)]))
    assert len(rows) == sizes[best]
    complement = [t for i, t in enumerate(TESTS) if best >> i & 1]
    print("summed original occurrences: raw, commuting, also not one-sided after G, signed survivors",
          *map(sum, zip(*stats)))
    print("union of all orientations:", len(allrows), "; membership patterns:", len(labels))
    print("original reps:", sizes[0], "; 4096-orientation min, max:", min(sizes), max(sizes))
    print("lexicographically first by mask integer:", best, "; complement", complement)
    print("all equally minimizing masks:", sizes.count(min(sizes)))
    if emit:
        np.save(Path(__file__).with_name("pauli_rows.npy"), rows, allow_pickle=False)
    return rows


def checks():
    # Independent exhaustive enumeration with scalar, local Pauli signs on
    # four sites (every site label); the tested subset includes negative cycles.
    # Compare against a literal orbit closure for selected diverse full-size cuts.
    for test in ("0127", "0134", "0236"):
        c = to_cut(test)
        row, _ = cut_rows(c)
        local = [LABELS.index(int(i)) for i in test]
        seen = set()
        for p in range(65536):
            x = sum(((p >> (4*j)) & 3) << (2*i) for j, i in enumerate(local))
            z = sum(((p >> (4*j+2)) & 3) << (2*i) for j, i in enumerate(local))
            if one_side(x, z) or one_side(x, z ^ G) or (x & G).bit_count() & 1:
                continue
            a, b = x, z
            orbit = {}
            sign = 1
            zero = False
            for _ in range(4):
                for d in (0, G):
                    delta = (a & b).bit_count() - (a & (b ^ d)).bit_count()
                    assert not delta % 2
                    v = ((b ^ d) << 16) | a
                    phase = -sign if delta % 4 else sign
                    if orbit.setdefault(v, phase) != phase:
                        zero = True
                sign *= -1 if (a & 0x8080).bit_count() % 2 else 1  # source of twisted edges
                a, b = rotate(a), rotate(b)
            assert (a, b, sign) == (x, z, 1)
            if not zero:
                seen.add(min(orbit))
        assert seen == set(map(int, row))
    # The 12 unsigned cyclic/complement orbits must cover every mixed 4|4 cut.
    covered = {}
    for t in TESTS + ("0246",):
        mask = to_cut(t)
        for _ in range(4):
            covered[mask] = covered[255 ^ mask] = t
            mask = ((mask & 0x77) << 1) | ((mask & 0x88) >> 3)
    assert set(covered) == {sum(1 << i for i in c) for c in combinations(range(8), 4)}
    print("independent scalar signed-orbit checks on three cuts and 70-side coverage: pass")
    # This moves the *state* and all its equations; it is not an extra
    # invariance of its ray. Relative rotation is R on A only.
    def relative(t):
        c = to_cut(t)
        return covered[(c & 0xF0) | ((c & 7) << 1) | ((c & 8) >> 3)]
    base = set(TESTS) - {"0134", "0367", "0136", "0145"}
    assert {relative(t) for t in base} == base
    assert {relative(t) for t in ("0134", "0367")} == {"0136", "0145"}
    print("relative rotation sends the first round-1 ten-orbit candidate to the second")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    census(args.emit)
    checks()

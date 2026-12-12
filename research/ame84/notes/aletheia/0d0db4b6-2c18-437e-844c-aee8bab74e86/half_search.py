"""Optional replay: find the partial array, then extract the nine-block circuit."""

from itertools import product, combinations
from pathlib import Path
from random import Random
import sys


def word(symbols):
    return sum(s << (2*i) for i, s in enumerate(symbols))


def support(x):
    return sum(bool((x >> (2*i)) & 3) << i for i in range(8))


MASK = [support(w) for w in range(65536)]


def span(gens):
    out = [0]
    for g in gens:
        out += [x ^ g for x in out]
    return out


def search(limit):
    rng = Random(4008)
    points = [p for p in product(range(4), repeat=3) if next((v for v in p if v), 0) == 1]
    mul2 = (0, 2, 3, 1)
    nbase = 0
    for trial in range(limit):
        cols = rng.sample(points, 8)
        gens = []
        for i in range(3):
            gens.extend((word(c[i] for c in cols), word(mul2[c[i]] for c in cols)))
        base = span(gens)
        if min(MASK[c].bit_count() for c in base[1:]) < 5:
            continue
        nbase += 1
        leader = [-1]*65536
        shells = {}
        for a in range(65536):
            if leader[a] != -1:
                continue
            small = 0
            for b in base:
                c = a ^ b
                leader[c] = a
                m = MASK[c]
                if m.bit_count() < 4:
                    small = -1
                if m.bit_count() == 4:
                    small |= 1 << m
            if small >= 0:
                shells[a] = small
        for a, b in combinations(shells, 2):
            c = leader[a ^ b]
            if c <= b or c not in shells:
                continue
            p, q, r = (shells[t] for t in (a, b, c))
            if (p & q) or (q & r) or (r & p):
                continue
            code = span(gens + [a, b])
            sides = {MASK[v]: v for v in code if MASK[v].bit_count() == 4}
            opposites = [v ^ sides[255 ^ t] for t, v in sides.items() if t < 128 and (255 ^ t) in sides]
            if len(opposites) == len(set(opposites)) and len(opposites) >= 3:
                print("trial, accepted bases:", trial, nbase)
                print("generators:", gens + [a, b])
                print("four-site directions, square cuts:", len(sides), len(opposites))
                return code
    raise AssertionError("discovery fixture not reproduced")


def extract(code):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "8b1a2379-587b-4fb2-99ec-b67fcb4221b4"))
    from ame512_core import integer_echelon, matvec_left
    from check_patch import WORDS

    generators = [code[1 << j] for j in range(8)]
    local_checks = {y for y in range(1, 65536) if MASK[y].bit_count() <= 4
                    and not any((y & g).bit_count() % 2 for g in generators)}
    witness = (1192, 2190, 3110)
    assert set(witness) <= local_checks and witness[0] ^ witness[1] ^ witness[2] == 0
    print("three four-local sign characters with zero XOR:", witness)
    sides = {MASK[w]: i for i, w in enumerate(code) if MASK[w].bit_count() == 4}
    pairs = [(u, sides[255 ^ t]) for t, u in sides.items() if t < 128 and (255 ^ t) in sides]
    assert len({u ^ v for u, v in pairs}) == len(pairs)
    rows = [{i: 1, i ^ u: -1, i ^ v: -1, i ^ u ^ v: 1} for u, v in pairs
            for i in range(256) if i == min(i, i ^ u, i ^ v, i ^ u ^ v)]
    print("integer phase matrix, not SAT (rows, cols):", len(rows), 256)
    _, basis, rank, _ = integer_echelon(rows, 256)
    first = min((z for z in basis[rank:] if sum(z.values()) % 2), key=len)
    patch = {w for i in first for w in rows[i]}
    rows = [r for r in rows if r.keys() <= patch]
    print("first circuit blocks, words, all blocks on those words:", len(first), len(patch), len(rows))
    _, basis, rank, _ = integer_echelon(rows, 256)
    b, c = basis[rank:]
    small = []
    for i, j in product(range(-4, 5), repeat=2):
        coeff = [i*b.get(k, 0) + j*c.get(k, 0) for k in range(len(rows))]
        if sum(coeff) % 2 and max(map(abs, coeff)) == 1:
            small.append({k: s for k, s in enumerate(coeff) if s})
    z = min(small, key=len)
    assert not matvec_left(z, rows, 256) and sum(z.values()) % 2
    ids = {w for k in z for w in rows[k]}
    assert len(z) == 9 and len(ids) == 18
    physical = {"".join(str((code[i] >> (2*j)) & 3) for j in range(8)) for i in ids}
    assert physical == set(WORDS)
    print("extracted nine blocks on the eighteen words in check_patch.py")


if __name__ == "__main__":
    extract(search(100))

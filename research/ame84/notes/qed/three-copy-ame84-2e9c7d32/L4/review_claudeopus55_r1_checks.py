"""Independent integer checks for the filed L4 review."""

from fractions import Fraction
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] /
                      "twisted-44-nogo-96644ba6" / "L3"))
from transport_verify_r1 import LABELS, PAIRS, SINGLES, graph_phases, matrix, twist

SITES = frozenset(range(8))
PERM = (4, 3, 6, 7, 2, 1, 0, 5)
LOW = 65535
CASES = {(c,): code for c, code in SINGLES.items()} | PAIRS


def orbit(cut):
    reps = []
    cut = frozenset(cut)
    for _ in range(4):
        reps.append(tuple(sorted(cut if 0 in cut else SITES - cut)))
        cut = frozenset(PERM[j] for j in cut)
    return "".join(map(str, min(reps)))


def flat_by_character_orthogonality(rows, cut):
    bits = [2 * LABELS.index(s) + b for s in cut for b in (0, 1)]
    complement = LOW ^ sum(1 << j for j in bits)
    characters = {0}
    for j in bits:
        rank_extension = rows[j] & complement
        if rank_extension in characters:
            return False
        characters |= {x ^ rank_extension for x in characters}
    return True


def check_graphs():
    cuts = [c for c in combinations(range(8), 4) if 0 in c]
    orbits = {orbit(c) for c in cuts}
    assert len(cuts) == 35 and len(orbits) == 13
    indices = tuple(LABELS.index(PERM[site]) for site in LABELS)
    images = [sum(((x >> (2 * j)) & 3) << (2 * k) for j, k in enumerate(indices))
              for x in range(65536)]
    assert len(set(images)) == 65536
    for x, y in enumerate(images):
        sign = 0
        for _ in range(4):
            sign ^= ((y >> 1) ^ (y >> 9)) & 1
            y = images[y]
        assert y == images[x] and sign == (x & 0xAAAA).bit_count() % 2
    print("All 65,536 destinations: literal T is a signed permutation and T^4 = D^tensor8.")
    for wanted, code in CASES.items():
        rows = matrix(code)
        q = graph_phases(rows)
        ga, gb, ha, hb, v, adjust = twist(rows, q, 3)
        g, h = ga | (gb << 8), ha | (hb << 8)
        assert ga and gb and adjust in (0, 2)
        # i^parity(g_X & h_X) X^g_X Z^h_X is Hermitian, traceless and squares to I.
        phase = ((ga & ha).bit_count() % 2) + ((gb & hb).bit_count() % 2) + adjust
        for x, y in enumerate(images):
            z = y ^ g
            amp_x = q[x] ^ ((v & x).bit_count() % 2)
            amp_z = q[z] ^ ((v & z).bit_count() % 2)
            assert (phase + 2 * ((h & y).bit_count() + amp_x - amp_z)) % 4 == 3
        assert all(flat_by_character_orthogonality(rows, c)
                   for k in range(4) for c in combinations(range(8), k))
        bad = [c for c in cuts if not flat_by_character_orthogonality(rows, c)]
        assert {orbit(c) for c in bad} == set(wanted)
        assert all(orbit(c) not in wanted for c in cuts if c not in bad)
    print("All twelve twists checked in literal destination order; rank-derived flatness agrees.")
    count = 0
    image_family = set()
    for p in permutations(range(8)):
        commute = all(p[PERM[s]] == PERM[p[s]] for s in SITES)
        invert = all(p[PERM[s]] == PERM[PERM[PERM[p[s]]]] for s in SITES)
        if commute or invert:
            count += 1
            for bad in CASES:
                image_family.add(frozenset(orbit(p[s] for s in c) for c in cuts if orbit(c) in bad))
    family = {frozenset(f) for f in CASES}
    assert count == 64 and image_family == family
    tests = list(orbits)
    essentials = frozenset(SINGLES)
    cores = (essentials | {"0134", "0367"}, essentials | {"0136", "0145"})
    for k in range(14):
        for c in combinations(tests, k):
            selected = frozenset(c)
            assert all(selected & f for f in family) == any(core <= selected for core in cores)
    print("Normalizer image family verified; all 8,192 orbit subsets give exactly the stated barrier.")


def check_mixed():
    g = [Fraction(1, 4**k) for k in range(5)] + [
        Fraction(0), Fraction(1, 64), Fraction(1, 32), Fraction(0)]
    comb0 = lambda a, b: comb(a, b) if 0 <= b <= a else 0
    values = [sum(g[k] * sum((-1)**i * comb0(m, i) * comb0(8 - m, k - i)
                              for i in range(k + 1)) for k in range(9))
              for m in range(9)]
    assert values == [Fraction(x, 128) for x in (843, 408, 299, 160, 91, 72, 27, 16, 43)]
    for k in range(4, 9):
        assert 0 <= g[k] <= Fraction(1, 4**(8 - k))
    print("Proposition 4 exact rows:", ", ".join(map(str, values)))
    ordinary_slack = 4 * g[5] - g[6]
    assert ordinary_slack == Fraction(-1, 64)
    print("Ordinary Bell-projector row 4*g(S)-g(S+t), |S|=5:", ordinary_slack)


if __name__ == "__main__":
    check_graphs()
    check_mixed()

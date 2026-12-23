"""Repaired A2 quantifiers: component bounds, not whole-radical bounds.

Does not start GAP. Local controls use the multiplication-table enumerator
in A2_ver1_check.py. The O5 transcript is re-read, not recomputed.
"""
from itertools import product
from pathlib import Path

from A2_ver1_check import dihedral, expiry, isos, table, d8, q8, s3, v4


def auts(g, gens):
    return list(isos(g, g, gens))


def c4_c2():
    elems = list(product(range(4), range(2)))
    g = table(elems, lambda x, y: ((x[0] + y[0]) % 4, x[1] ^ y[1]))
    return g, [elems.index((1, 0)), elems.index((0, 1))]


def elementary(p, rank):
    elems = list(product(range(p), repeat=rank))
    g = table(elems, lambda x, y: tuple((a + b) % p for a, b in zip(x, y)))
    gens = [elems.index(tuple(1 if i == j else 0 for i in range(rank)))
            for j in range(rank)]
    return g, gens


# Orders dividing 4: only C2^2 is noncyclic, and its Aut group is S3.
assert len(v4) == 4
assert len(auts(v4, [1, 2])) == 6
assert len(auts(s3, [1, 2])) == 6

# Order 8 realises the binary companion bound; Q8 does not qualify.
g, gens = c4_c2()
assert len(g) == 8 and len(auts(g, gens)) == 8
assert len(d8) == 8 and len(auts(d8, [1, 2])) == 8
assert len(q8) == 8 and len(auts(q8, [1, 2])) == 24

# Smallest noncyclic odd order is 9, and that group is not a 3-group Aut example.
e, eg = elementary(3, 2)
assert len(e) == 9 and len(auts(e, eg)) == 48

# S3 is a complete order-6 base with abelianization C2, so its 3-part is trivial.
assert len(s3) == 6
centre = [x for x in range(6) if all(s3[x][y] == s3[y][x] for y in range(6))]
assert centre == [0]
derived = {0}
for x in range(6):
    for y in range(6):
        # x^-1 y^-1 x y, with identity 0 and left-inverse the unique z with g[z][x]=0.
        xi = s3[x].index(0)
        yi = s3[y].index(0)
        derived.add(s3[s3[s3[xi][yi]][x]][y])
assert derived == {0, 2, 4}

b2, b3, b5 = 2**11, 3**9, 5**8
nilmixed = 8 * b3
odd_companion = 9 * b3
binary_only = b2 * 512
direct_odd = 6 * min(b3, b5)
direct_binary = 128 * b2
twisted = 6 * 2**22
nondirect = 2 * 72 * 128
numbers = [b2, nondirect, b3, direct_odd, nilmixed, direct_binary, twisted]
assert numbers == [2048, 18432, 19683, 118098, 157464, 262144, 25165824]
assert numbers == sorted(set(numbers))
assert b5 == 390625 and b5 > nilmixed
assert odd_companion == 177147 and odd_companion > nilmixed
assert binary_only == 1048576 and binary_only > nilmixed
assert min(direct_odd, direct_binary, twisted) == direct_odd

# Extra fixed Sylow factors cannot undercut a component bound.
for extra in (1, 2, 8, 9, 512):
    assert 6 * b3 * extra >= direct_odd
    assert 128 * b2 * extra >= direct_binary
    assert 6 * 2**22 * extra >= twisted
    assert b3 * extra >= nilmixed or extra < 8

# Saved O5 census: odd abelianization includes the empty invariant list.
transcript = Path(__file__).resolve().parents[1] / "g11" / "O5_check_bounds.out"
text = transcript.read_text(encoding="utf-8", errors="replace")
assert "groups 2..127, centreless, centreless through 63: [ 1267, 95, 38 ]" in text
start = text.index("odd abelianization")
stop = text.index("complete among them:")
triples = text[start:stop].count("[") - 1
assert triples == 14
assert "complete among them: [  ]" in text
assert "noncyclic odd p-groups through 85: 21, with p-group Aut: [  ]" in text

print("A2 REV CASES PASS")
print("thresholds", numbers)
print("odd companion product", odd_companion, "binary-only product", binary_only)

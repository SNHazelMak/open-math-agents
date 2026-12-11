"""Check the critical z=1 family by projection rank, with no frame orbit reduction."""

from functools import lru_cache
from itertools import combinations

RANKS = (1, 2, 2, 2, 2, 2, 2, 2)
DIM = 6
vectors = range(1 << DIM)
full = tuple(vectors)
options = [(0,)] + [(0, v) for v in vectors if v] + sorted({
    tuple(sorted((0, a, b, a ^ b))) for a, b in combinations(vectors[1:], 2)
})
assert len(options) == 715
all_options = (1 << len(options)) - 1


def add(a, b):
    return tuple(sorted({u ^ v for u in a for v in b}))


@lru_cache(maxsize=None)
def completing(space):
    if len(space) < 16:
        return 0
    if space == full:
        return all_options
    members = set(space)
    # |U+V| = |U||V|/|U intersect V|.
    return sum(1 << j for j, v in enumerate(options)
               if len(space) * len(v) == len(full) * sum(x in members for x in v))


def frame(h):
    # The coordinate with pivot p is solved from h.x=0; the others are free.
    p = (h & -h).bit_length() - 1
    basis = [(1 << j) ^ (int(bool(h & (1 << j))) << p) for j in range(7) if j != p]
    cols = [sum(((row >> j) & 1) << i for i, row in enumerate(basis)) for j in range(7)]
    return (tuple(sorted({0, cols[0]})),
            *(add((0, cols[j]), (0, cols[j + 1])) for j in (1, 3, 5)))


nodes = [0] * (len(RANKS) + 1)


def search(prefix, newly_completed_triples, inherited, first):
    n = len(prefix)
    nodes[n] += 1
    if n == len(RANKS):
        return 1
    allowed = inherited
    for triple in newly_completed_triples:
        allowed &= completing(triple)
        if not allowed:
            return 0
    possible = allowed & -(1 << first)
    descendants = 0
    while possible:
        bit = possible & -possible
        possible ^= bit
        j = bit.bit_length() - 1
        v = options[j]
        triples = (add(add(a, b), v) for a, b in combinations(prefix, 2))
        descendants += search((*prefix, v), triples, allowed, j)
    return descendants


codes = 0
for h in range(1, 1 << sum(RANKS[:4])):
    start = frame(h)
    triples = (add(add(a, b), c) for a, b, c in combinations(start, 3))
    codes += search(start, triples, all_options, 0)

print(f"Frames: 127 (all codimension-one subspaces of the 7-bit projection)")
print(f"Nodes by number of assigned sites: {nodes[4:]}")
print(f"Distance >=5 leaves: {codes}")
assert codes == 0

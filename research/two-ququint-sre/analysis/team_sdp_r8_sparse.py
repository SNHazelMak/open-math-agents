"""Equivalent sparse affine equations via partial Fourier transform of each swap."""
from collections import Counter
from functools import reduce
from itertools import permutations
from math import gcd
from time import perf_counter

from analysis.team_sdp_r7_affine import representatives
from analysis.team_sdp_r7_bases import PHASE, PRIME
from analysis.team_sdp_r7_gram import P, Q, coord, local_rows, np, orbit_codes
from analysis.team_sdp_r7_orbits import NEG, Orbits
from analysis.team_sdp_r8_face import insert


WEIGHTS = np.array([[4, 0, 0, 0], [-1, 1, 2, 0], [-1, -1, -1, 1],
                    [-1, -1, 1, -1], [-1, 1, -2, 0]], dtype=int)


def spectators():
    others = []
    for q in Q:
        for b in representatives(q):
            cols = representatives(q, b)
            others.append(np.column_stack((np.full(len(cols), NEG[b]), cols)))
    others = np.vstack(others)
    score = np.full(len(others), np.iinfo(np.int64).max)
    for order in permutations(range(4)):
        np.minimum(score, orbit_codes(P[others[:, order]].transpose(0, 2, 1)), out=score)
    return others[np.unique(score, return_index=True)[1]]


def normal(row):
    r = tuple(sorted((int(i), int(a), int(b)) for i, (a, b) in row.items() if a or b))
    if not r:
        return r
    d = reduce(gcd, (c for _, a, b in r for c in (a, b)))
    if next(c for _, a, b in r for c in (a, b) if c) < 0:
        d = -d
    return tuple((i, a//d, b//d) for i, a, b in r)


def subtract(a, b):
    row = a.copy()
    for i, (x, y) in b.items():
        c, d = row.get(i, (0, 0))
        row[i] = c-x, d-y
    return normal(row)


def comparison():
    """Check both universal swap row spans under exact reduction modulo 101."""
    _, a, b = local_rows(0, 0)
    root5 = int(1 + 2*(PHASE[1] + PHASE[4])) % PRIME
    old = (a + root5*b) % PRIME
    pos = P[::25, :2]
    ph = WEIGHTS[(pos @ pos.T) % 5]
    index = np.unique(np.minimum(np.arange(625), NEG), return_inverse=True)[1].reshape(25, 25)
    pivots = []
    for u in range(25):
        for r in range(u+1, 25):
            row = np.zeros((2, 313), dtype=int)
            for a, b, j in ((u, r, 1), (r, u, -1)):
                c = ph[b, :, [0, 2]] + root5*ph[b, :, [1, 3]]
                np.add.at(row[0], index[a], j*c[0])
                np.add.at(row[1], index[a], j*c[1])
            for v in row:
                insert(v % PRIME, pivots)
    assert len(pivots) == 144
    oldspace = []
    for row in old:
        assert not insert(row, pivots)
        insert(row, oldspace)
    assert len(oldspace) == len(pivots)
    print(f"universal old and sparse swap ranks modulo {PRIME}: {len(pivots)}; spans match",
          flush=True)


def sparse_rows(orbit, four):
    pos = P[::25, :2]
    p = -P[four].sum(axis=0)
    x = np.broadcast_to(np.r_[0, 0, four], (625, 6)).copy()
    x[:, 0] = coord(3*p + P)
    x[:, 1] = coord(3*p - P)
    ids, powers = orbit.pinned(x)
    ids = ids.reshape(25, 25)
    weights = (26**(3-powers.astype(int))).reshape(25, 25)
    ph = WEIGHTS[(pos @ pos.T) % 5]
    cache = {}

    def row(u, r):
        if (u, r) not in cache:
            out = {}
            for i, (a, b, c, d) in zip(ids[u], weights[u, :, None]*ph[r]):
                aa, bb, cc, dd = out.get(i, (0, 0, 0, 0))
                out[i] = aa+a, bb+b, cc+c, dd+d
            cache[u, r] = ({i: (a, b) for i, (a, b, _, _) in out.items() if a or b},
                           {i: (c, d) for i, (_, _, c, d) in out.items() if c or d})
        return cache[u, r]

    neg = ((-pos) % 5) @ np.array([5, 1])
    for u in range(25):
        for r in range(u+1, 25):
            if r == neg[u] or (u, r) > tuple(sorted((neg[u], neg[r]))):
                continue
            for a, b in zip(row(u, r), row(r, u)):
                c = subtract(a, b)
                if c:
                    yield c


def run():
    start = perf_counter()
    comparison()
    orbit = Orbits()
    four = spectators()
    print(f"inequivalent spectator multisets={len(four)}", flush=True)
    unique = set()
    raw = 0
    for f in four:
        equations = list(sparse_rows(orbit, f))
        raw += len(equations)
        unique.update(equations)
    hist = Counter(map(len, unique))
    assert max(hist) <= 50
    active = {i for r in unique for i, _, _ in r}
    print(f"nonzero before dedup={raw}; distinct normalized rows={len(unique)} "
          f"active columns={len(active)}; total nonzeros={sum(map(len, unique))}")
    print(f"nonzeros per row histogram={sorted(hist.items())}")
    print(f"exact sparse assembly wall={perf_counter()-start:.3f}s")


if __name__ == "__main__":
    run()

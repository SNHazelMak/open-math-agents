"""Construct certified row bases for the 125 reduced cones, at each charge."""
from time import perf_counter

from analysis.team_sdp_r7_gram import P, Q, coord, np

PRIME = 101
ROOT = pow(2, 20, PRIME)
assert ROOT != 1 and pow(ROOT, 5, PRIME) == 1
PHASE = np.array([pow(ROOT, k, PRIME) for k in range(5)], dtype=np.int16)
INVERSE = [0] + [pow(k, -1, PRIME) for k in range(1, PRIME)]
POSITION = P[::25, :2]
POS_DIGITS = np.array([5, 1])


def prep():
    a, b = np.indices((25, 25))
    c = (-(POSITION[a] + POSITION[b]) % 5) @ POS_DIGITS
    triples = np.column_stack((a.ravel(), b.ravel(), c.ravel()))
    triples = np.sort(triples, axis=1)
    symmetrized, ids = np.unique(triples, axis=0, return_inverse=True)
    lookup = np.full(25**3, -1)
    p = (triples @ np.array([625, 25, 1]))
    lookup[p] = ids
    x = POSITION[symmetrized]
    shear = np.stack((x[..., 0]**2, x[..., 0]*x[..., 1], x[..., 1]**2), axis=-1)
    sums = shear.sum(axis=1) % 5
    # Use 1/2 for the two diagonal coefficients in the shear exponent.
    chars = ((sums[:, None] - sums[None, :]) * [3, 1, 3] % 5) @ np.array([25, 5, 1])
    groups = [np.flatnonzero(chars.ravel() == i) for i in range(125)]
    ordered = POSITION[np.column_stack((a.ravel(), b.ravel(), c.ravel()))]
    return ordered, ids, lookup, groups


def field_rows(labels, ordered, ids, lookup):
    data = P[labels]
    out = ((ordered[None, :, :, :] + data[:, None, :, :2]) % 5) @ POS_DIGITS
    out = np.sort(out, axis=-1) @ np.array([625, 25, 1])
    target = lookup[out]
    assert (target >= 0).all()
    ex = np.einsum("bpat,bat->bp", ordered[None] + 3*data[:, None, :, :2], data[:, :, 2:]) % 5
    result = np.zeros((len(labels), 117**2), dtype=np.int16)
    np.add.at(result, (np.arange(len(labels))[:, None], 117*target + ids), PHASE[ex])
    return result % PRIME


def make_basis(q, data, n=2400):
    ordered, ids, lookup, groups = data
    rng = np.random.default_rng(7202 + q)
    # Cover each of the 625 ordered displacement pairs at least once.
    a = rng.integers(0, 625, size=n)
    b = rng.integers(0, 625, size=n)
    k = np.arange(625)
    a[:625] = 25*(k // 25) + rng.integers(25, size=625)
    b[:625] = 25*(k % 25) + rng.integers(25, size=625)
    triples = np.sort(np.column_stack((a, b, coord(P[q] - P[a] - P[b]))), axis=1)
    bases = [[] for _ in groups]
    pivots = [[] for _ in groups]
    echelon = [np.zeros((len(g), len(g)), dtype=np.int32) for g in groups]
    remaining = set(range(125))
    for low in range(0, len(triples), 128):
        values = field_rows(triples[low:low+128], ordered, ids, lookup)
        for i in sorted(remaining):
            g = groups[i]
            where = pivots[i]
            rows = echelon[i]
            sub = values[:, g].astype(np.int32)
            for j, p in enumerate(where):
                sub -= sub[:, p, None] * rows[j]
                sub %= PRIME
            for j, row in enumerate(sub):
                nz = np.flatnonzero(row)
                if not len(nz):
                    continue
                p = nz[0]
                row[:] = row * INVERSE[row[p]] % PRIME
                rows[len(where)] = row
                where.append(p)
                bases[i].append(triples[low+j])
                sub[j+1:] -= sub[j+1:, p, None] * row
                sub[j+1:] %= PRIME
                if len(where) == len(g):
                    remaining.remove(i)
                    break
        if not remaining:
            break
    ranks = [len(b) for b in bases]
    print(f"charge={P[q].tolist()} modular ranks={sum(ranks)}/{sum(map(len, groups))} "
          f"complete sectors={125-len(remaining)}/125 samples={min(low+128, n)}", flush=True)
    if remaining:
        print(f"deficits: {[(i, len(groups[i])-ranks[i]) for i in sorted(remaining)]}", flush=True)
    return bases, not remaining


def run():
    t0 = perf_counter()
    data = prep()
    for q in Q:
        start = perf_counter()
        _, full = make_basis(q, data)
        print(f"charge basis wall={perf_counter()-start:.3f}s", flush=True)
        assert full
    print(f"exact modular basis audit wall={perf_counter()-t0:.3f}s")


if __name__ == "__main__":
    run()

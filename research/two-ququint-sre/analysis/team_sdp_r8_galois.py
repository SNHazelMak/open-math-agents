"""Count a rational affine parametrization using cyclotomic Galois covariance."""
import argparse
from collections import Counter
from time import perf_counter

from analysis.team_sdp_r7_gram import P, coord, np
from analysis.team_sdp_r7_orbits import Orbits


def similitude(orbits, k):
    """Image under (u,v)->(u,kv), determined by rescaling the alternating form."""
    result = np.full(orbits.size, -1, dtype=int)
    for _, _, _, forms, pairs, weights in orbits.tables:
        codes = np.arange(5**len(pairs))
        scaled = codes.copy() if not pairs else ((k*(codes[:, None] // weights % 5)) % 5) @ weights
        before = forms.ravel()
        after = forms[:, scaled].ravel()
        valid = before >= 0
        assert np.array_equal(valid, after >= 0)
        result[before[valid]] = after[valid]
        assert np.array_equal(result[before[valid]], after[valid])
    assert np.array_equal(np.sort(result), np.arange(orbits.size))
    return result


def cycle_counts(permutation, indices):
    unseen = set(map(int, indices))
    counts = Counter()
    while unseen:
        i = unseen.pop()
        j = permutation[i]
        n = 1
        while j != i:
            unseen.remove(j)
            j = permutation[j]
            n += 1
        counts[n] += 1
    return sorted(counts.items())


def coordinates(s, ids):
    a = {}
    b = {}
    for i in sorted(ids):
        if i in a:
            continue
        indices = [i]
        j = s[i]
        while j != i:
            indices.append(j)
            j = s[j]
        for j in indices:
            a[j] = i, 1
        if len(indices) > 1:
            for t, j in enumerate(indices):
                b[j] = -i, (-1)**t
    return a, b


def rational_rows(s, orbit):
    from analysis.team_sdp_r8_sparse import comparison, normal, sparse_rows, spectators

    comparison()
    a, b = coordinates(s, orbit.normal_id)
    four = spectators()
    unique = set()
    for spectators4 in four:
        for row in sparse_rows(orbit, spectators4):
            real, radical = Counter(), Counter()
            for i, c, d in row:
                ix, _ = a[i]
                real[ix] += c
                radical[ix] += d
                if i in b:
                    ix, sign = b[i]
                    real[ix] += 5*d*sign
                    radical[ix] += c*sign
            for line in (real, radical):
                r = normal({i: (v, 0) for i, v in line.items()})
                if r:
                    unique.add(tuple((i, c) for i, c, _ in r))
    return unique


def run(assemble=False):
    start = perf_counter()
    orbit = Orbits()
    s = similitude(orbit, 2)
    assert np.array_equal(s[s[s[s]]], np.arange(orbit.size))
    assert np.array_equal(s[s], similitude(orbit, 4))
    rng = np.random.default_rng(802)
    tuples = rng.integers(0, 625, size=(4096, 6))
    tuples[:, -1] = coord(-P[tuples[:, :-1]].sum(axis=1))
    moved = coord(P[tuples] * [1, 1, 2, 2])
    assert np.array_equal(s[orbit.ids(tuples)], orbit.ids(moved))
    ids = orbit.normal_id
    c = cycle_counts(s, ids)
    d = cycle_counts(s[s], ids)
    print(f"pin-normal similitude cycles (length,count): s={c}, s^2={d}")
    print(f"Galois-compatible real coefficient count including normalization: "
          f"{sum(n for _, n in d)}")
    if assemble:
        rows = rational_rows(s, orbit)
        active = {i for r in rows for i, _ in r}
        assert len(active) == sum(n for _, n in d)
        print(f"distinct rational rows={len(rows)} active={len(active)} "
              f"max row width={max(map(len, rows))} total nonzeros={sum(map(len, rows))}; "
              f"wall={perf_counter()-start:.3f}s")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--assemble", action="store_true")
    run(parser.parse_args().assemble)

"""Exact modular pivot checks for removal of the degree-six opposite-pair face."""
from collections import Counter
from time import perf_counter

from analysis.team_sdp_r7_bases import INVERSE, PRIME, field_rows, make_basis, prep
from analysis.team_sdp_r7_gram import Q, local_rows, np
from analysis.team_sdp_r7_spectrum import characters


def insert(row, pivots):
    row = row.astype(np.int32, copy=True)
    for p, v in pivots:
        row -= row[p] * v
        row %= PRIME
    found = np.flatnonzero(row)
    if not len(found):
        return False
    p = found[0]
    pivots.append((p, row * INVERSE[row[p]] % PRIME))
    return True


def face(q, data):
    ordered, ids, lookup, groups = data
    labels, _, _ = local_rows(q, q)
    rows = field_rows(labels, ordered, ids, lookup).astype(np.int32)
    assert np.array_equal(labels[0], [0, 0, q])
    pins = (26 * rows[1:] - rows[0]) % PRIME
    sectors = []
    for cols in groups:
        block = pins[:, cols]
        pivots = []
        for row in np.unique(block, axis=0):
            insert(row, pivots)
        sectors.append(pivots)
    ranks = [len(p) for p in sectors]
    # 168 is a characteristic-zero upper bound on the sum: see round8.md.
    assert sum(ranks) == 168
    return sectors, ranks


def complements(q, data):
    sectors, ranks = face(q, data)
    print(f"charge={q}; exact pin sum={sum(ranks)}, sector rank counts="
          f"{sorted(Counter(ranks).items())}", flush=True)
    bases, full = make_basis(q, data)
    assert full
    for k in characters(q, identify_conjugates=True):
        rows = field_rows(np.asarray(bases[k]), *data[:3])
        pivots = sectors[k]
        kept = [label for label, row in zip(bases[k], rows[:, data[3][k]])
                if insert(row, pivots)]
        assert len(pivots) == len(bases[k]) == ranks[k] + len(kept)
        print(f"charge={q} sector={k} full={len(bases[k])} "
              f"pin={ranks[k]} reduced={len(kept)}", flush=True)
        yield k, np.asarray(kept)


def run():
    start = perf_counter()
    data = prep()
    orders = [len(rows) for q in Q for _, rows in complements(q, data)]
    assert len(orders) == 15
    print(f"exact reduced cone orders: {orders}; wall={perf_counter()-start:.3f}s")


if __name__ == "__main__":
    run()

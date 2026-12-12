"""Exact implicit degree-six Gram SDP; run from the research directory."""
import os
from itertools import combinations, permutations, product
from time import perf_counter

for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np

P = np.array(list(product(range(5), repeat=4)), dtype=np.int16)
POWER = np.array([125, 25, 5, 1], dtype=np.int16)
INV = np.array([0, 1, 3, 2, 4], dtype=np.int16)
PERMS = tuple(permutations(range(3)))
Q = (0, 5)


def coord(x):
    return (x % 5) @ POWER


def pairing(x, y):
    return (np.sum(x[..., 2:] * y[..., :2] - x[..., :2] * y[..., 2:], axis=-1)) % 5


def orbit_codes(x):
    """Row space in exact RREF, followed by the alternating Gram."""
    x = np.asarray(x, dtype=np.int16)
    n, _, k = x.shape
    mat = x.copy()
    rank = np.zeros(n, dtype=np.intp)
    pivots = np.zeros(n, dtype=np.int64)
    for j in range(k):
        nonzero = (mat[:, :, j] != 0) & (np.arange(4) >= rank[:, None])
        i = np.flatnonzero(nonzero.any(axis=1))
        v = nonzero[i].argmax(axis=1)
        r = rank[i]
        row = mat[i, v] * INV[mat[i, v, j], None] % 5
        mat[i, v] = mat[i, r]
        mat[i] = (mat[i] - mat[i, :, j, None] * row[:, None, :]) % 5
        mat[i, r] = row
        rank[i] += 1
        pivots[i] |= 1 << j
    if k > 5:
        raise ValueError("ordered record accepts at most five vectors")
    code = pivots.copy()
    for r in range(4):
        for j in range(k):
            use = (r < rank) & ((pivots & (1 << j)) == 0)
            code[use] = code[use] * 5 + mat[use, r, j]
    # Use a fixed digit length for the pivot mask plus free entries.
    length = rank * (k - rank)
    code *= 5**(6 - length)
    for i, j in combinations(range(k), 2):
        code = code * 5 + pairing(x[:, :, i], x[:, :, j])
    return code


def sextic_keys(labels):
    """Exact unordered orbit ID of each zero-sum sextuple (small batches)."""
    labels = np.asarray(labels)
    assert labels.ndim == 2 and labels.shape[1] == 6
    assert np.all(P[labels].sum(axis=1) % 5 == 0)
    ans = np.full(len(labels), np.iinfo(np.int64).max)
    for order in permutations(range(6), 5):
        np.minimum(ans, orbit_codes(P[labels[:, order]].transpose(0, 2, 1)), out=ans)
    return ans


def triples(q):
    a, b = np.indices((625, 625), dtype=np.int16)
    c = coord(P[q] - P[a] - P[b])
    mask = (a <= b) & (b <= c)
    return np.column_stack((a[mask], b[mask], c[mask]))


def triple_orbits(q, t):
    """The q-little-group row orbits using precisely the round-six invariant."""
    ans = np.full(len(t), np.iinfo(np.int64).max)
    qrows = np.broadcast_to(P[q], (len(t), 4))
    for a, b, _ in PERMS:
        x = np.stack((qrows, P[t[:, a]], P[t[:, b]]), axis=-1)
        np.minimum(ans, orbit_codes(x), out=ans)
    return np.unique(ans, return_index=True, return_counts=True)


def local_rows(q, b):
    """Raw cubic Gram row indices and exact lifted null equations.

    Output (rows, A, B): (A+B*sqrt(5)) times this row submatrix is zero.
    Row zero of A+B*sqrt(5) is the multiplied twisted purity equation.
    """
    a = np.arange(625)
    p = coord(P[q] - P[b] - P)
    a = a[a <= p]
    p = coord(P[q] - P[b] - P[a])
    rel = (P[a] - 3 * (P[q] - P[b])) % 5
    size = 2 - (a == p)
    exp = pairing(rel[:, None], rel[None, :])
    A = np.array([4, -1, -1, -1, -1])[exp] * size - 100 * np.eye(len(a), dtype=int)
    B = np.array([0, 1, -1, -1, 1])[exp] * size
    return np.sort(np.column_stack((a, p, np.full(len(a), b))), axis=1), A, B


def compress():
    """Pair operators on the 117 centered symmetric triples; shear characters."""
    positions = P[::25, :2]
    a, b = np.indices((25, 25))
    c = (-(positions[a] + positions[b]) % 5) @ np.array([5, 1])
    mask = (a <= b) & (b <= c)
    t = np.column_stack((a[mask], b[mask], c[mask]))
    x = positions[t]
    numeric = np.stack((x[..., 0]**2, x[..., 0]*x[..., 1], x[..., 1]**2), axis=-1)
    shear = numeric.sum(axis=1) % 5
    labels = (shear[:, None] - shear[None, :]) % 5
    sizes = np.bincount((labels @ np.array([25, 5, 1])).ravel(), minlength=125)
    assert len(t) == 117 and sizes.sum() == 13689
    return sizes


def run():
    t0 = perf_counter()
    for q in Q:
        t = triples(q)
        assert len(t) == 65417
        _, reps, sizes = triple_orbits(q, t)
        print(f"charge={P[q].tolist()} order={len(t)} row orbits={len(reps)} "
              f"sizes={sorted(sizes.tolist())}")
        for b in range(625):
            rows, A, B = local_rows(q, b)
            assert len(rows) == len(np.unique(rows, axis=0)) == 313
            assert (P[rows].sum(axis=1) % 5 == P[q]).all()
            p = P[q] - P[b]
            a = P[np.arange(625) <= coord(p - P)]
            size = 2 - np.all((2*a - p) % 5 == 0, axis=1)
            ex = 3 * pairing(a, p) % 5
            assert np.array_equal(A[0], np.array([4, -1, -1, -1, -1])[ex]*size - 100*(np.arange(313) == 0))
            assert np.array_equal(B[0], np.array([0, 1, -1, -1, 1])[ex]*size)
    sizes = compress()
    k, count = np.unique(sizes, return_counts=True)
    print(f"compressed order={sizes.sum()} shear block orders/multiplicities={list(zip(k.tolist(), count.tolist()))}")
    # Replay the orbit classifier on a generic tuple and its transforms.
    t = np.array([125, 5, 25, 1, 31, 0])
    t[-1] = coord(-P[t[:-1]].sum(axis=0))
    v = P[262]
    transvected = coord(P[t] + pairing(P[t], v)[:, None] * v)
    assert len(set(sextic_keys(np.stack((t, t[::-1], transvected))))) == 1
    print(f"exact structural audit wall={perf_counter()-t0:.3f}s")


if __name__ == "__main__":
    run()

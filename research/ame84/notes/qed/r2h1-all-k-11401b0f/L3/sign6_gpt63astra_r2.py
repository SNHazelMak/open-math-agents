"""Exact support test for sign functions of six bits, modulo quadratics and AGL."""
from itertools import combinations
from random import Random
import numpy as np


def masks(n, k):
    return [sum(1 << i for i in a) for a in combinations(range(n), k)]


X = np.arange(64, dtype=np.int32)
Y = np.arange(1 << 20, dtype=np.int32)
CUBES = masks(6, 3)
PAIRS = masks(6, 2)
HIGH = masks(6, 4) + masks(6, 5)
MON = ((X[None, :] & X[:, None]) == X[:, None]).astype(np.int32)
LOC = (1 << np.arange(20, dtype=np.int32))


def induced(group_high, rng):
    """Generate invertible transvections preserving the high terms, with translations."""
    h = MON[group_high].sum(axis=0, dtype=np.int32) % 2
    aff = []
    for a in range(64):
        for b in range(64):
            if (a == 0) != (b == 0) or (a & b).bit_count() & 1:
                continue
            p = X ^ (a * np.array([(b & int(x)).bit_count() % 2 for x in X]))
            # Translation after the invertible linear map.
            t = h[p[None, :] ^ X[:, None]]
            keep = np.flatnonzero((((t - h) @ MON[:, HIGH]) % 2 == 0).all(1))
            if keep.size:
                image = ((MON[CUBES][:, p] @ MON[:, CUBES]) % 2) @ LOC
                offsets = ((t[keep] @ MON[:, CUBES]) % 2) @ LOC
                for j in np.unique(offsets):
                    aff.append((image, j))
    rng.shuffle(aff)
    return h, aff


def subset_xor(images):
    a = np.array([0], dtype=np.int32)
    for img in images:
        a = np.concatenate((a, a ^ img))
    return a


def orbits(aff):
    """Union whole arrays of generator edges, retaining extra reps if not all used."""
    roots = Y.copy()
    stale = 0
    for img, c in aff[:48]:
        perm = subset_xor(img) ^ c
        left, right = roots, roots[perm]
        if np.array_equal(left, right):
            stale += 1
            if stale >= 5:
                break
            continue
        stale = 0
        while True:
            a, b = np.minimum(left, right), np.maximum(left, right)
            if np.array_equal(a, b):
                break
            np.minimum.at(roots, b, a)
            while not np.array_equal(roots, roots[roots]):
                roots = roots[roots]
            left, right = roots, roots[perm]
    return np.flatnonzero(roots == Y)


def check(h, reps, images, chars):
    """Try every alternating matrix as a correction of each representative."""
    z = np.arange(1 << len(PAIRS), dtype=np.int32)
    failures = []
    records = []
    best = []
    for r in reps:
        f = 1 - 2 * ((h + (((r & LOC) != 0).astype(np.int32) @ MON[CUBES])) % 2)
        arr = (f[None, :] * f[X[1:, None] ^ X[None, :]]) @ chars
        good = z
        for i in np.argsort(np.count_nonzero(arr, axis=1)):
            good = good[arr[i, images[i][good]] != 0]
            if not good.size:
                break
        if not good.size:
            bad = np.zeros_like(z)
            for i, im in enumerate(images):
                bad += (arr[i, im] == 0)
            failures.append((int(r), int(bad.min())))
            records.append((arr, bad))
        best.append(len(good))
    print("representatives", len(reps), "min solutions", min(best),
          "failure count", len(failures), "failures (mask,min misses)", failures, flush=True)
    return records


def planes(chars):
    """Return planes, annihilator-of-sum index, and nondegenerate pairings."""
    lines = np.array([(a, b, a ^ b) for a in range(1,64) for b in range(a+1,64)
                      if b < a ^ b], dtype=np.int32)
    assert len(lines) == 651
    dual = np.all(chars[lines] == 1, axis=1)
    summands = (np.uint64(1) << X.astype(np.uint64))
    mask = dual.astype(np.uint64) @ summands
    plane_mask = summands[lines].sum(1) | np.uint64(1)
    order = np.argsort(plane_mask)
    intersection = mask[:, None] & mask[None, :]
    ab = np.take(order, np.searchsorted(plane_mask[order], intersection), mode="clip")
    ab[plane_mask[ab] != intersection] = -1
    valid = ~np.any(dual[:, lines], axis=2)
    assert np.all(valid.sum(0) == 256)
    return lines, ab, valid


def packs(arr, candidate, images, lines, chars):
    """Successful corrections for each of 651**2 possible primal-dual pairs."""
    result = np.full((651,651), np.iinfo(np.uint64).max, dtype=np.uint64)
    bits = np.uint64(1) << X.astype(np.uint64)
    for j in range(3):
        u = lines[:,j]
        nonzero = np.zeros((64,64), dtype=np.uint64)
        for a in range(1,64):
            v = images[a-1,candidate]
            hit = ((arr[a-1,v] != 0) | (arr[a-1, v ^ X[:,None]] != 0))
            nonzero[a] = hit.astype(np.uint64) @ bits
        # For valid primal-dual pairs the annihilator of u in the dual
        # plane has precisely one nonzero element.
        eta = np.where(chars[u[:,None,None], lines[None,:,:]] == 1,
                       lines[None,:,:], 0).max(2)
        result &= nonzero[u[:,None], eta]
    return result.ravel()


def decompositions(ab, valid):
    i, j = np.triu_indices(651, 1)
    for a in range(649):
        keep = (a < i) & (ab[a,i] >= 0) & valid[j, ab[a,i]]
        b, c = i[keep], j[keep]
        assert np.all(ab[b,c] >= 0) and np.all(ab[a,c] >= 0)
        yield np.array([a * 651 + ab[b,c], b * 651 + ab[a,c],
                        c * 651 + ab[a,b]], dtype=np.int32)


def test_splits(records, images, chars):
    lines, ab, valid = planes(chars)
    rng = np.random.default_rng(2016)
    work = []
    for arr, bad in records:
        candidates = np.lexsort((rng.permutation(len(bad)), bad))
        first = packs(arr, candidates[:64], images, lines, chars)
        work.append((arr, candidates, first, []))
    total = 0
    for triple in decompositions(ab, valid):
        total += triple.shape[1]
        for _, _, success, leftovers in work:
            a,b,c = triple
            miss = (success[a] & success[b] & success[c]) == 0
            if miss.any():
                leftovers.append(triple[:,miss])
    assert total == 15554560
    print("unordered decompositions per representative", total, flush=True)
    for k, (arr, candidates, first, leftovers) in enumerate(work):
        rest = np.concatenate(leftovers, axis=1) if leftovers else np.empty((3,0), dtype=np.int32)
        count = rest.shape[1]
        used = 64
        while rest.size and used < 512:
            success = packs(arr, candidates[used:used+64], images, lines, chars)
            a,b,c = rest
            rest = rest[:, (success[a] & success[b] & success[c]) == 0]
            used += 64
        print("case", k, "uncovered after first 64:", count, "after", used,
              ":", rest.shape[1], flush=True)
        if rest.size:
            # Every split must have a direction whose Walsh support
            # projects onto all 16 possible characters of the opposite sites.
            full = np.zeros((64,64), dtype=bool)
            for u in range(1,64):
                nz = arr[u-1] != 0
                for e in range(1,64):
                    if chars[u,e] == 1:
                        full[u,e] = np.all((nz | nz[X ^ e])[chars[u] == 1])
            for j in range(3):
                split = np.unique(rest[j])
                ok = np.zeros(len(split),dtype=bool)
                for r in range(3):
                    u = lines[split//651, r]
                    dual = lines[split%651]
                    eta = np.where(chars[u[:,None],dual] == 1, dual, 0).max(1)
                    ok |= full[u,eta]
                assert ok.all(), (k, j, split[~ok][:10])
            print("all residual triples have complete projections at all three sites")
    print("all three-site tests passed")


if __name__ == "__main__":
    rng = Random(789)
    images = np.array([subset_xor([((p ^ (p & u)) if (p & u).bit_count() == 1
                                   else p if (p & u) == p else 0) for p in PAIRS])
                       for u in range(1, 64)])
    chars = np.array([[(-1) ** ((int(x) & int(v)).bit_count() % 2) for x in X] for v in X],
                     dtype=np.int32)
    records = []
    for high in [[], [15], [15, 51], [15, 51, 60], [31], [31, 39], [31, 39, 57]]:
        print("high masks", high, flush=True)
        h, aff = induced(high, rng)
        assert aff
        reps = orbits(aff)
        assert len(reps) < 10000
        records.extend(check(h, reps, images, chars))
    test_splits(records, images, chars)

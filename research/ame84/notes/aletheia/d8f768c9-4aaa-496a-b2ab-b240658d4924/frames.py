"""Exhaust distance-five binary four-spaces via two complementary sites."""
import os
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMBA_NUM_THREADS"):
    os.environ[key] = "1"

from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations
import json
from pathlib import Path
import numba
from numba import njit
import numpy as np


def geometry():
    lines = {tuple(sorted((a, b, a ^ b))) for a, b in combinations(range(1, 16), 2)}
    sites = sorted(lines) + [(a,) for a in range(1, 16)] + [()]
    assert len(sites) == 51
    # A chart is indexed by the ordered pair sent to E,F. Enumerate inverse
    # changes of basis; each chart has 6*6 choices of local bases.
    pos = {s: j for j, s in enumerate(sites)}
    e, f = pos[(1, 2, 3)], pos[(4, 8, 12)]
    maps = np.empty((51, 51, 36, 51), dtype=np.uint8)
    size = np.zeros((51, 51), dtype=np.int64)
    for a, b, c, d in permutations(range(1, 16), 4):
        table = [0]
        for v in (a, b, c, d):
            table += [x ^ v for x in table]
        if len(set(table)) < 16:
            continue
        image = [pos[tuple(sorted(table[x] for x in s))] for s in sites]
        i, j = image[e], image[f]
        maps[i, j, size[i, j], image] = np.arange(51)
        size[i, j] += 1
    assert size.sum() == 20160 and np.count_nonzero(size == 36) == 560
    inc = np.array([[all(not ((u & v).bit_count() % 2) for v in s)
                     for u in range(1, 16)] for s in sites], dtype=np.int64)
    block = np.zeros((51, 16), dtype=np.int64)
    for i, s in enumerate(sites):
        for u in range(16):
            block[i, u] = sum(((u & v).bit_count() % 2) << j for j, v in enumerate(s[:2]))
    return e, f, maps, size, inc, block


@njit
def least_tail(seq, maps, size):
    n = len(seq)
    tmp = np.empty(n - 2, dtype=np.int64)
    for i in range(n):
        for j in range(n):
            for k in range(size[seq[i], seq[j]]):
                # Sort only the remaining sites after this ordered pair.
                count = 0
                for p in range(n):
                    if p == i or p == j:
                        continue
                    x = maps[seq[i], seq[j], k, seq[p]]
                    q = count
                    while q and tmp[q - 1] > x:
                        tmp[q] = tmp[q - 1]
                        q -= 1
                    tmp[q] = x
                    count += 1
                for q in range(n - 2):
                    if tmp[q] < seq[q + 2]:
                        return False
                    if tmp[q] > seq[q + 2]:
                        break
    return True


def catalogue(e, f, maps, size, inc, depths):
    def visit(seq, counts):
        depths[len(seq)] += 1
        if len(seq) == 8:
            yield seq
            return
        for j in range(seq[-1] if len(seq) > 2 else 0, 51):
            nxt = counts + inc[j]
            if nxt.max() > 3:
                continue
            child = seq + (j,)
            if least_tail(np.array(child), maps, size):
                yield from visit(child, nxt)
    yield from visit((e, f), inc[e] + inc[f])


@njit
def count_extensions(pool, n, good, stack, depth, totals):
    # pool consists of common higher neighbours, in increasing order.
    totals[depth] += n
    if depth == 7:
        return
    for i in range(n - 1):
        m = 0
        for j in range(i + 1, n):
            if good[pool[i] ^ pool[j]]:
                stack[depth, m] = pool[j]
                m += 1
        if m:
            count_extensions(stack[depth], m, good, stack, depth + 1, totals)


@njit
def census(seq, block, weights):
    code = np.zeros(16, dtype=np.int64)
    for site in seq:
        code = (code << 2) | block[site]
    assert np.min(weights[code[1:]]) >= 5
    assert len(np.unique(code >> 12)) == 16
    good = np.ones(4096, dtype=np.bool_)
    for r in range(4096):
        for w in code:
            if weights[r ^ w] <= 4:
                good[r] = False
                break
    vertices = np.flatnonzero(good)
    totals = np.zeros(8, dtype=np.int64)
    count_extensions(vertices, len(vertices), good, np.empty((7, len(vertices)), dtype=np.int64),
                     1, totals)
    return totals


def main():
    print("numpy", np.__version__, "numba", numba.__version__)
    test = np.ones(8, dtype=np.bool_)
    test[0] = False
    control = np.zeros(8, dtype=np.int64)
    count_extensions(np.arange(1, 8), 7, test, np.empty((7, 7), dtype=np.int64), 1, control)
    assert control.tolist() == [0, 7, 21, 35, 35, 21, 7, 1]
    weights = np.array([sum(bool(v & (3 << j)) for j in range(0, 16, 2))
                        for v in range(65536)], dtype=np.int64)
    e, f, maps, size, inc, block = geometry()
    depths, hist, ranks = Counter(), Counter(), Counter()
    total = np.zeros(8, dtype=np.int64)
    digest = sha256()
    for seq in catalogue(e, f, maps, size, inc, depths):
        counts = census(np.array(seq), block, weights)
        digest.update(bytes(seq))
        total += counts
        hist[tuple(map(int, counts[1:3]))] += 1
        ranks[(sum(j < 35 for j in seq), sum(35 <= j < 50 for j in seq), seq.count(50))] += 1
    print("canonical prefixes", dict(depths))
    print("rank profiles (2,1,0)", sorted(ranks.items()))
    print("sha256 of concatenated anchored site IDs", digest.hexdigest())
    print("totals K1..K7", total[1:].tolist())
    # Only after enumeration: compare the invariant histogram to the team's run.
    log = Path(__file__).resolve().parents[3] / "teams" / "885f9caf-6207-4f8d-a41c-d58eac95449e" / "r2-support" / "progress.jsonl"
    previous = Counter()
    with log.open(encoding="utf8") as stream:
        for line in stream:
            if '"six_frame"' in line:
                row = json.loads(line)
                if row["six_frame"] == 1:
                    previous.clear()
                previous[row["vertices"], row["edges"]] += 1
            elif '"six_done"' in line and not json.loads(line)["after"]:
                break
    print("distinct (vertices, edges) pairs", len(hist), "histogram agrees:", hist == previous)
    assert hist == previous and total[7] == 0


if __name__ == "__main__":
    main()

"""Referee cross-checks in physical coordinates. Run with Python 3.12 -B."""

import itertools as it
import json
import random
from collections import Counter
from math import comb

import numpy as np

from check_census import HERE, SUB, rows
from check_fourier import physical
from native_runtime import load


def ips(a, b):
    return (a & b).bit_count() & 1


def word_data(row):
    words = physical(row["conf"])
    assert len(set(words)) == 1024
    cols = [v for s in row["conf"] for v in (*SUB[s][1:], 0, 0)[:2]]
    assert all(sum(0 != (ips(a, c) | ips(a, d))
                   for c, d in zip(cols[::2], cols[1::2])) >= 5 for a in range(1, 64))
    for w in words:
        syndrome = 0
        for j, v in enumerate(cols):
            if w >> j & 1:
                syndrome ^= v
        assert syndrome == 0
    return words


def masks():
    return sorted(sum(1 << j for j in t) for t in it.combinations(range(8), 4))


def fibres(words, cut):
    site_mask = sum(3 << (2*j) for j in range(8) if cut >> j & 1)
    f = Counter(w & site_mask for w in words)
    assert len(f) == 256 and set(f.values()) == {4}
    return tuple(x for x, w in enumerate(words) if not w & site_mask)


def spectrum(words):
    # Use direct Walsh signs and synchronous intersections in a random
    # new basis; do not replay any spectral witness.
    ix = np.arange(1024, dtype=np.int64)
    dot = (np.bitwise_count(ix[:, None] & ix) & 1).astype(bool)
    allowed = np.ones_like(dot)
    unrestricted = {x for x in range(1, 1024)}
    for cut in masks():
        c = fibres(words, cut)
        d = fibres(words, 255 ^ cut)
        permitted = dot[list(c)].any(axis=0)
        for a in d[1:]:
            allowed[a] &= permitted
            unrestricted.discard(a)
    while True:
        new = allowed.copy()
        changed = []
        for a in sorted(set(range(1, 1024)) - unrestricted):
            k = np.flatnonzero(allowed[a])
            if not len(k):
                return a
            nodiff = np.flatnonzero(np.all(dot[k] == dot[k[:1]], axis=0))[1:]
            new[nodiff] &= dot[a] == dot[k[0], nodiff, None]
        for a in np.flatnonzero((new != allowed).any(axis=1)):
            unrestricted.discard(int(a))
            changed.append(a)
        if not changed:
            return None
        allowed = new


def challenge_sample(records):
    rng = random.Random(840413579)
    data = []
    by_key = {r["key"]: r for r in records}
    for key in rng.sample(sorted(by_key), 20):
        words = word_data(by_key[key])
        order = list(range(10))
        rng.shuffle(order)
        mixed = [words[sum(((x >> j) & 1) << b for j, b in enumerate(order))]
                 for x in range(1024)]
        data.append((key, spectrum(mixed)))
    print("Independent uniform sample (key, empty derivative or undecided):", data, flush=True)


def hadamards():
    # Full dephased matrices over these groups, not regular-form witnesses.
    # In both groups an inner product of four roots vanishes iff there are
    # opposite pairs, so no floating point or phase tolerances enter.
    for m in (4, 8):
        def ortho(first, second):
            v = Counter((a-b) % m for a, b in zip(first, second))
            return all(v[s] == v[(s+m//2) % m] for s in v)

        z = (0,)*4
        candidates = [(0, *v) for v in it.product(range(m), repeat=3) if ortho((0, *v), z)]
        count = 0
        for i, j, k in it.combinations(candidates, 3):
            matrix = (z, i, j, k)
            is_hadamard = all(ortho(a, b) for a, b in it.combinations(matrix, 2))
            faces = {}
            for d, e in it.product(range(1, 4), repeat=2):
                faces[d, e] = [(matrix[x][y] + matrix[x ^ d][y ^ e]
                               - matrix[x ^ d][y] - matrix[x][y ^ e]) % m
                               for x in range(4) if x < x ^ d
                               for y in range(4) if y < y ^ e]
            axes = [(d, e) for d, e in faces if all(
                v == [int((d == a) != (e == b))*(m//2)]*4
                for (a, b), v in faces.items() if d == a or e == b)]
            assert bool(axes) == is_hadamard
            if is_hadamard:
                count += 1
                assert all(len({v & 1 for v in values}) == 1 for values in faces.values())
                bits = {p: v[0] & 1 for p, v in faces.items()}
                assert all(not (bits[i, 1] ^ bits[i, 2] ^ bits[i, 3]) for i in (1, 2, 3))
                assert all(not (bits[1, j] ^ bits[2, j] ^ bits[3, j]) for j in (1, 2, 3))
                assert bits[1, 1]*bits[2, 2] == bits[1, 2]*bits[2, 1]
        print(f"Mod {m}: {len(candidates)} balanced rows, {count} matrices up to row order", flush=True)


def test_modular_kernel(sol):
    m = 16  # native dimension two, so M = 4 * 2**2
    theta = np.array([(0, *v) for v in it.product(range(m), repeat=3)], dtype=np.int32)
    idx = np.arange(4)
    pairs = list(it.combinations_with_replacement(range(1, 4), 2))
    truth = {}
    for d, e in pairs:
        rectangles = theta + theta[:, idx ^ d ^ e] - theta[:, idx ^ d] - theta[:, idx ^ e]
        for s in (0, 1):
            truth[d, e, s] = ((rectangles % m) == s*(m//2)).all(axis=1)
    good = 0
    for signs in it.product((-1, 0, 1), repeat=len(pairs)):
        eq = [(d, e, s) for (d, e), s in zip(pairs, signs) if s >= 0]
        valid = np.ones(len(theta), dtype=bool)
        for r in eq:
            valid &= truth[r]
        expected = {tuple(v) for v in theta[valid].tolist()}
        assert sol.global_phase.check(eq, 2)[0] == bool(expected)
        arr = np.array(eq, dtype=np.int32).reshape(-1, 3)
        assert bool(sol.characters.setup(2, len(eq), arr)) == bool(expected)
        if not expected:
            continue
        good += 1
        P = np.empty((5, 4), dtype=np.int32)
        sol.characters.dll.torus_param.argtypes = [sol.global_phase.ip]
        n = sol.characters.dll.torus_param(P)
        assert 1 <= n <= 5
        P = (P[:n] - P[:n, :1]) % m
        actual = {tuple(P[0].tolist())}
        for v in P[1:].tolist():
            actual = {tuple((a+c*b) % m for a, b in zip(w, v))
                      for w in actual for c in range(m)}
        assert actual == expected
    assert good > 0
    print(f"Modular solver and kernel agree with 729 brute-force systems ({good} feasible).", flush=True)


def final_cores(row):
    # Regenerate the chart's form ordering from physical fibres; evaluate
    # identities directly as sums of Walsh evaluations at actual corners.
    sol = load()
    from components import saturate

    test_modular_kernel(sol)
    words = word_data(row)
    windex = {w: x for x, w in enumerate(words)}
    allow = sol.backbone.solve_row(sol.r.Geo(2, 6, 2), row, True)
    assert all(s == 0 for _, _, s in sol.global_phase.fixed(allow))
    _, free = sol.characters.gauge(allow)
    cuts = [t for t in masks() if t < 128]
    geoms = [(t, fibres(words, t)[1:], fibres(words, t ^ 255)[1:]) for t in cuts]
    free = [k for k in free if any(ips(k, d) and ips(k, e)
                                  for _, A, C in geoms for d in A for e in C)]
    assert len(free) == 43
    char = [[-1 if ips(k, x) else 1 for k in free] for x in range(1024)]
    forms, blocks, locations = {}, [], []
    for cut, A, C in geoms:
        pending = set(words)
        for r in range(1024):
            if words[r] not in pending:
                continue
            orbit = sorted(windex[words[r] ^ words[d] ^ words[e]]
                           for d, e in it.product((0, *A), (0, *C)))
            pending.difference_update(words[x] for x in orbit)
            pair_faces = []
            for d, e in it.product(C, A):
                orbit_faces = []
                for x in orbit:
                    y, z, w = (windex[words[x] ^ s] for s in (words[d], words[e], words[d] ^ words[e]))
                    if min(x, y, z, w) != x:
                        continue
                    v = tuple((a - b - c + d) // 4
                              for a, b, c, d in zip(char[x], char[y], char[z], char[w]))
                    # The draft uses the lesser of the two negative bitmasks.
                    pm = sum((b == 1) << j for j, b in enumerate(v))
                    nm = sum((b == -1) << j for j, b in enumerate(v))
                    v = tuple(-b for b in v) if nm > pm else v
                    orbit_faces.append(forms.setdefault(v, len(forms)))
                assert len(orbit_faces) == 4
                pair_faces.append(orbit_faces)
            blocks.append(pair_faces)
            locations.append((cut, r))
        assert not pending
    H = np.array(list(forms), dtype=np.int64).T
    assert H.shape == (43, 27896) and len(blocks) == 2240
    assert locations[768] == (sum(1 << j for j in (0, 3, 4, 5)), 0)
    W, piv, _ = saturate(H)
    assert np.array_equal(W[:, piv], np.eye(43, dtype=np.int64))
    shadow = (1 << np.arange(43)) @ (W & 1)

    proofs = json.loads((HERE / "last_seven_cores.json").read_text())
    assert len(proofs) == 7
    for h, payload in proofs.items():
        h = int(h)
        target = payload["block"]
        assert target == 768 and len(payload["axes"]) == 9
        forced = {}
        for i, pairs in enumerate(blocks):
            bits = [{ips(int(shadow[f]), h) for f in faces} for faces in pairs]
            assert all(len(x) == 1 for x in bits)
            m = [x.pop() for x in bits]
            assert all(m[a] ^ m[a+1] ^ m[a+2] == 0 for a in (0, 3, 6))
            assert all(m[a] ^ m[a+3] ^ m[a+6] == 0 for a in (0, 1, 2))
            if any(m):
                zeros_r = [i for i in range(3) if not any(m[3*i:3*i+3])]
                zeros_c = [j for j in range(3) if not any(m[j::3])]
                assert len(zeros_r) == len(zeros_c) == 1
                forced[i] = 3*zeros_r[0]+zeros_c[0]
        for axis, proof in enumerate(payload["axes"]):
            check = [0]*43
            half = 0
            for b, a, slot, weight in proof:
                assert (b == target and a == axis) or forced.get(b) == a
                assert 0 <= slot < 20
                pairs = [j for j in range(9) if j//3 == a//3 or j % 3 == a % 3]
                pair = pairs[slot//4]
                half += weight * (pair != a)
                for j, x in enumerate(H[:, blocks[b][pair][slot % 4]]):
                    check[j] += weight * int(x)
            assert half % 2 == 1 and not any(check)
    print("All 63 stored last-class integer identities pass physical-coordinate replay.", flush=True)


def main():
    assert __debug__
    records = rows()
    # Independent MacWilliams coefficient calculation with direct expansion.
    failed = 0
    for a, b, c, d in it.product(range(56, 64), range(8), range(8), range(8)):
        if a + b + c + d != 63:
            continue
        poly = [0]*9
        for w, count in [(0, 1), (5, a), (6, b), (7, c), (8, d)]:
            for i, j in it.product(range(9-w), range(w+1)):
                poly[i+j] += 3**i * comb(8-w, i) * (-1)**j * comb(w, j) * count
        assert not all(v >= 0 and v % 64 == 0 for v in poly)
        failed += 1
    assert failed == 120
    print("Frame-free spectra rejected independently:", failed, flush=True)
    challenge_sample(records)
    hadamards()
    final_cores(next(r for r in records if r["key"] == 85848042902006))


if __name__ == "__main__":
    main()

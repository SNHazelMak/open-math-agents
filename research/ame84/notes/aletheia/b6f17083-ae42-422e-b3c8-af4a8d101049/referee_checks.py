"""Independent T² phase check and a sampled orbit-cancelled triangle test."""

import gzip
import json
from collections import defaultdict
from itertools import product
from math import isqrt
from pathlib import Path

from verify import PAIRS, histogram_keys, pauli_cells, sign_checks, transform


def pxz(p):
    return 2 * (p & 1) + ((p >> 1) & 1), (p & 4) // 2 + ((p >> 3) & 1)


def y(p):
    x, z = pxz(p)
    return (x & z).bit_count()


def pauli(p, d):
    x, z = pxz(p)
    return d ^ x, y(p) + 2 * (z & d).bit_count()


def coefficient(p, s):
    # Trace against the literal local signed swap D_0 SWAP. Use no
    # symplectic trace formula to obtain the phase of this coefficient.
    count = [0] * 4
    for a, b in product(range(4), repeat=2):
        ra, e0 = pauli(p[0], b)
        rb, e1 = pauli(p[1], a)
        u, e2 = pauli(s[0], ra)
        v, e3 = pauli(s[1], rb)
        if (u, v) == (a, b):
            count[((b & 2) + e0 + e1 + e2 + e3) % 4] += 1
    z = (count[0] - count[2], count[1] - count[3])
    if z == (0, 0):
        return None
    assert z in ((4, 0), (0, 4), (-4, 0), (0, -4))
    return ((4, 0), (0, 4), (-4, 0), (0, -4)).index(z)


def signed_rep(w, bilinear):
    # Rotation constructed as destination assignment within each half.
    phases = {}
    v = w
    exponent = sum(map(y, w))
    for k in range(4):
        for g in (0, 4):
            x = tuple(t ^ g for t in v)
            delta = (exponent + 2 * k * bilinear - sum(map(y, x))) % 4
            assert delta in (0, 2)
            if x in phases:
                assert phases[x] == delta
            phases[x] = delta
        dest = [0] * 8
        for j, value in enumerate(v):
            dest[4 * (j // 4) + (j + 1) % 4] = value
        exponent += 2 * (dest[0] + dest[4])
        v = tuple(dest)
    rep = min(phases)
    return rep, phases[rep]


def load():
    cells, ordinary, shadow, _, shadow_kernel = pauli_cells()
    histograms = histogram_keys()
    index = {row: i for i, row in enumerate(histograms)}

    def key(word, table):
        labels = [table[word[i], word[j]] for i, j in PAIRS]
        return index[tuple(labels.count(t) for t in range(16))]

    signed_zero = {key(w, ordinary) for w, a, _ in sign_checks() if a}
    keys = []
    for n, h in enumerate(histograms):
        pairs = [min(C) for i, C in enumerate(cells) for _ in range(h[i])]
        word = [0] * 8
        for (i, j), (a, b) in zip(PAIRS, pairs):
            word[i], word[j] = a, b
        shifted = key([v ^ 4 for v in word], ordinary)
        forbidden = (max(word.count(0), word.count(4)) in range(4, 8)
                     or sum(word) % 2 or n in signed_zero or shifted in signed_zero)
        keys.append(None if forbidden else min(n, shifted))

    with gzip.open(Path(__file__).with_name("primal.json.gz"), "rt") as f:
        cert = json.load(f)
    table = dict(zip(sorted(set(keys) - {None}), map(int, cert["n"]), strict=True))
    a = [table.get(k, 0) for k in keys]
    grid = [index[tuple(row.count(i) for i in range(16))]
            for row in product(range(16), repeat=4)]
    b = [0] * len(grid)
    for j, v in zip(grid, transform([a[i] for i in grid], shadow_kernel)):
        b[j] = v
    return lambda w, is_b: b[key(w, shadow)] if is_b else a[key(w, ordinary)]


def check(output, bilinear, value, local):
    rows = [local[output[i], output[j]] for i, j in PAIRS]
    weights = defaultdict(lambda: [0, 0])
    count = 0
    for parts in product(*rows):
        w = [0] * 8
        phase = 0
        for (i, j), (a, b, c) in zip(PAIRS, parts):
            w[i], w[j] = a, b
            phase += c
        if not value(w, bilinear) or (not bilinear and phase % 2):
            continue
        label, sign = signed_rep(tuple(w), bilinear)
        phase = (phase + sign) % 4
        weights[label][phase % 2] += 1 if phase < 2 else -1
        count += 1
    target = 65536 * value(output, bilinear)
    terms = [(r*r + i*i) * value(w, bilinear) for w, (r, i) in weights.items()]
    assert sum(map(isqrt, terms))**2 >= target
    print("bilinear" if bilinear else "ordinary", output, "target positive:", bool(target),
          "terms:", count, "orbits:", len(terms), "cancelled:", terms.count(0))


def main():
    local = {}
    for p in product(range(16), repeat=2):
        row = []
        for s in product(range(16), repeat=2):
            e = coefficient(p, s)
            assert (e is not None) == (p[0] ^ p[1] ^ s[0] ^ s[1] == 4)
            if e is not None:
                assert e % 2 == (sum(map(y, p)) + sum(map(y, s))) % 2
                row.append((*s, e))
        local[p] = row
    value = load()
    chosen = ((0,) * 8, (0, 4, 0, 4, 4, 0, 4, 0),
              (2, 7, 9, 8, 3, 6, 8, 7), (13, 6, 15, 3, 7, 7, 1, 14))
    for b, w in product((False, True), chosen):
        check(w, b, value, local)
    print("PASS exact local traces and sampled signed-orbit-folded T² triangle rows")


if __name__ == "__main__":
    main()

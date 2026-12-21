"""Verify the new primal, including all 2*16^4 physical first-moment boxes.

No LP, SDP, archived orbit/permutation array, float file, or pickle is read.
The b6 combinatorial kernels are reused; the moment map is recomputed from
the four literal complex Pauli-pair kernels with Gaussian integer arithmetic.
"""
import gzip
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

import numpy as np

from cert_verify import (B6, DIGITS, HERE, N, OLD, PAIRS, decode_primal, mul,
                         pair_actions, physical, sector, y)

sys.path.insert(0, str(B6))
import verify as b6


def check_lp(table, den, key, indexing):
    hs, hi, cells, ids, shadow, F, S, bad_shadow = indexing
    seqs = list(product(range(16), repeat=4))
    idx = [hi[tuple(u.count(i) for i in range(16))] for u in seqs]
    vals = [table[i] for i in idx]
    assert b6.transform(vals, F) == [N * t for t in vals]
    transformed = b6.transform(vals, S)
    bell = [None] * len(hs)
    for i, t in zip(idx, transformed):
        assert bell[i] in (None, t)
        bell[i] = t
    assert all(0 <= 33*t <= N*den for t in bell) and all(bell[i] == 0 for i in bad_shadow)
    anchors = {key((z,) * 8) for z in (0, 4)}
    assert all(t == den if i in anchors else 0 <= 33*t <= den for i, t in enumerate(table))
    assert all(bell[key((z,) * 8, shadow)] == 0 for z in (0, 4))

    weight = [sum(t != 0 for t in min(c)) for c in cells]
    weight_sum = [0] * 9
    for u, t in zip(seqs, vals):
        weight_sum[sum(weight[i] for i in u)] += t * prod(len(cells[i]) for i in u)
    assert weight_sum == [den * v for v in (1, 0, 0, 0, 0, 840, 4620, 21000, 39075)]
    sizes = Counter(shadow.values())
    assert sum(t * prod(sizes[i] for i in u) for u, t in zip(seqs, transformed)) == N**2 * den
    assert all(shadow[a,b] == shadow[b,a] for a,b in shadow)
    props = []
    for i in range(16):
        p = {(b6.q(a) ^ b6.q(b), b6.bracket(a ^ b, 4), shadow[a ^ 4, b ^ 4])
             for (a, b), j in shadow.items() if j == i}
        assert len(p) == 1
        props.append(p.pop())
    for u, t in zip(seqs, transformed):
        if sum(props[i][0] for i in u) % 2 or sum(props[i][1] for i in u) % 2:
            assert not t
        translated = tuple(props[i][2] for i in u)
        assert bell[hi[tuple(translated.count(j) for j in range(16))]] == t
    b6.subset_shadows(transformed, shadow, den)
    b6.all_cauchy(table, ids, "ordinary", True)
    b6.all_cauchy(bell, shadow, "bilinear", False)
    print("original LP, caps, weight sums, subset shadows, translated rows: PASS")


def physical_readouts(fam, p, lab, fac):
    acts = pair_actions()
    trig = (np.array([1, 0, -1, 0]), np.array([0, 1, 0, -1]))
    kernel = np.array([acts[fam, x] for x in range(16)])
    kr, ki = (h[kernel].astype(np.int64) for h in trig)
    target_phase = fac if fam == "L" else np.roll(fac, -2, axis=1)
    diff = (fac - target_phase) % 4
    R, I = (np.zeros(N, dtype=np.int64) for _ in range(2))
    for arr, h in zip((R, I), trig):
        arr[lab] = p[:, None] * h[diff]
    R, I = R.reshape((16,)*4), I.reshape((16,)*4)
    for ax in range(4):
        def apply(k, t):
            return np.moveaxis(np.tensordot(k, t, axes=([1], [ax])), 0, ax)
        R, I = apply(kr, R) - apply(ki, I), apply(ki, R) + apply(kr, I)
    assert not I.any()
    return R.ravel()  # denominator 4*sum(p)


def outside_example(p, lab, fac):
    """One weight-three expectation of this particular *diagonal mixture*."""
    w = (0, 4, 0, 0, 0, 5, 0, 1)
    shift = sum((w[a] ^ w[b]) << (4*(3-j)) for j, (a, b) in enumerate(PAIRS))
    owner, phase = np.full(N, -1), np.zeros(N, dtype=int)
    owner[lab] = np.arange(len(lab))[:, None]
    phase[lab] = fac
    src = lab.ravel()
    src = src[owner[src] == owner[src ^ shift]]
    exp = phase[src] - phase[src ^ shift]
    for j, (a, b) in enumerate(PAIRS):
        u, v = w[a], w[b]
        local = [mul(u, t) + mul(u ^ t, v) + 2*y(v) for t in range(16)]
        exp += np.asarray(local)[DIGITS[src, j]]
    weights = p[owner[src]]
    assert np.array([0, 1, 0, -1])[exp % 4] @ weights == 0
    val = int(np.array([1, 0, -1, 0])[exp % 4] @ weights)
    return w, Fraction(val, 4 * int(p.sum()))


def check(data):
    if not __debug__:
        raise RuntimeError("Run without -O")
    table, den, key, indexing = decode_primal(data["primal"])
    check_lp(table, den, key, indexing)
    nums = list(map(int, data["p_num"]))
    d = int(data["p_den"])
    assert len(nums) == 8192 and min(nums) >= 0 and sum(nums) == d > 0
    # Each partial tensor sum gets one unit phase per original entry:
    # the sum of input absolute values is 4*d. Products for the box
    # comparisons below are Python integers, not fixed-width squares.
    assert 8 * d < 2**62
    lab, fac = sector()
    p = np.array(nums, dtype=np.int64)
    print("ordinary denominator:", den, "orbit denominator:", d, "occupied:", sum(n > 0 for n in nums))
    for fam in ("L", "G"):
        amps = physical_readouts(fam, p, lab, fac)
        nonzero, touched, min_slack = 0, set(), None
        for xs, u in zip(product(range(16), repeat=4), amps, strict=True):
            w = physical(fam, xs)
            a = table[key(w)]
            v = int(u)**2
            slack = (4*d)**2 * a - den * v
            assert slack >= 0, (fam, xs, slack)
            if u:
                nonzero += 1
                touched.add(a)
                if a != den:
                    min_slack = slack if min_slack is None else min(min_slack, slack)
        print(f"{fam}: all {N} boxes PASS; {nonzero} nonzero first moments, "
              f"{len(touched)} attained table values; least non-anchor slack at nonzero readout "
              f"{Fraction(min_slack, den*(4*d)**2)}")
        if fam == "G":
            boxes = Counter()
            cert = json.loads((OLD / "cert_first_moment.json").read_text())
            for row in cert["weights"]:
                if row["family"] == fam:
                    xs = tuple(row["x"])
                    i = np.ravel_multi_index(xs, (16,)*4)
                    assert 324 * int(amps[i]) == -4*d
                    boxes[Fraction(table[key(physical(fam, xs))], den)] += 1
            print("separator G labels: all first moments -1/324; squared bounds",
                  {str(v): n for v, n in boxes.items()})
    w, value = outside_example(p, lab, fac)
    assert table[key(w)] == 0 and value != 0
    print("outside L/G, this diagonal mixture has moment", value, "at", w, "(AME requires zero)")
    print("PASS")


if __name__ == "__main__":
    with gzip.open(HERE / "extended_primal.json.gz", "rt") as f:
        check(json.load(f))

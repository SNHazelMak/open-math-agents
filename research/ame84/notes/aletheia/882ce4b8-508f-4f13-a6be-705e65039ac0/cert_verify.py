"""Verify the physical first-moment separator with integer Pauli phases.

Inputs: the JSON separator and the *rational* b6f17083 primal. No optimizer,
floating readout, saved orbit, or pickle is used. Run Python without -O.
"""
import gzip
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "84ec098c-3f1c-47ee-aa57-9c0af6386df9"
B6 = HERE.parent / "b6f17083-ae42-422e-b3c8-af4a8d101049"
PAIRS = ((0, 2), (4, 6), (1, 3), (5, 7))
N = 16**4
DIGITS = np.array(list(product(range(16), repeat=4)), dtype=np.int16)


def y(a):
    return ((a & 3) & (a >> 2)).bit_count()


def mul(a, b):
    """P_a P_b = i^mul(a,b) P_(a xor b)."""
    return (y(a) + y(b) - y(a ^ b) + 2 * ((a >> 2) & b).bit_count()) % 4


def check_local_algebra():
    def column(a, k):
        xh, xl, zh, zl = ((a >> i) & 1 for i in range(4))
        h, l = k >> 1, k & 1
        return k ^ (xh << 1) ^ xl, (xh*zh + xl*zl + 2*(zh*h + zl*l)) % 4

    assert [column(4, k) for k in range(4)] == [(0, 0), (1, 0), (2, 2), (3, 2)]
    for a, b, k in product(range(16), range(16), range(4)):
        j, e = column(b, k)
        i, f = column(a, j)
        c, g = column(a ^ b, k)
        assert i == c and (e + f - g - mul(a, b)) % 4 == 0
        assert column(b, j) == (k, (e + 2*y(b)) % 4)  # transpose column


def sector():
    check_local_algebra()
    # Rotating an odd-position pair into an even-position pair reverses
    # its order and applies D on its first site: P_t -> D P_t^T.
    swap = [2 * y(t) + mul(4, t) for t in range(16)]
    seen = set()
    labels, phases = [], []
    for seed in range(N):
        if seed in seen:
            continue
        orb, exps = [], []
        u, e = seed, 0
        while u not in seen:
            seen.add(u)
            orb.append(u)
            exps.append(e)
            a, b, c, d = (u >> 12, (u >> 8) & 15, (u >> 4) & 15, u & 15)
            u = ((c ^ 4) << 12) | ((d ^ 4) << 8) | (a << 4) | b
            e = (e + swap[c] + swap[d] + 1) % 4  # divide by mu = -i
        assert u == seed and len(orb) == 4
        if e == 0:
            labels.append(orb)
            phases.append(exps)
    assert len(seen) == N and len(labels) == 8192
    labels = np.array(labels, dtype=np.int32)
    assert np.array_equal(labels ^ 0x4444, np.roll(labels, -2, axis=1))
    return labels, np.array(phases, dtype=np.int16)


def translation(family, x):
    return x ^ (4 if family == "G" else 0)


def physical(family, xs):
    w = [0] * 8
    for (a, b), x in zip(PAIRS, xs, strict=True):
        w[a], w[b] = translation(family, x), x
    return tuple(w)


def pair_actions():
    # On a vectorized Bell matrix P_t, (P_u x P_v) acts as P_u P_t P_v^T.
    actions = {}
    for fam, x in product("LG", range(16)):
        u = translation(fam, x)
        actions[fam, x] = np.array([
            (mul(u, t) + mul(u ^ t, x) + 2 * y(x)) % 4 for t in range(16)
        ], dtype=np.int16)
        assert all((u ^ t ^ x) == (t ^ (4 if fam == "G" else 0)) for t in range(16))
    return actions


def decode_primal(primal):
    # Reuse only the audited *integer file format* routines in b6/verify.py.
    sys.path.insert(0, str(B6))
    import verify

    cs, ids, shadow, F, S = verify.pauli_cells()
    hs = verify.histogram_keys()
    hi = {h: i for i, h in enumerate(hs)}

    def key(w, tab=ids):
        cells = tuple(tab[w[a], w[b]] for a, b in PAIRS)
        return hi[tuple(cells.count(j) for j in range(16))]

    bad, bad_shadow = set(), set()
    for w, ordinary, bilinear in verify.sign_checks():
        if ordinary:
            bad.add(key(w))
        if bilinear:
            bad_shadow.add(key(w, shadow))
    reps = []
    for i, h in enumerate(hs):
        pairs = [min(c) for c, count in zip(cs, h) for _ in range(count)]
        w = [0] * 8
        for (a, b), (u, v) in zip(PAIRS, pairs, strict=True):
            w[a], w[b] = u, v
        j = key(tuple(s ^ 4 for s in w))
        zeros = max(w.count(0), w.count(4))
        kill = i in bad or j in bad or sum(s & 1 for s in w) % 2 or 4 <= zeros < 8
        reps.append(None if kill else min(i, j))
    keys = sorted(set(reps) - {None})
    den = int(primal["d"])
    nums = list(map(int, primal["n"]))
    assert den > 0 and len(keys) == len(nums) == 1175 and all(0 <= n <= den for n in nums)
    values = dict(zip(keys, nums, strict=True))
    values[None] = 0
    return [values[g] for g in reps], den, key, (hs, hi, cs, ids, shadow, F, S, bad_shadow)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    cert = json.loads((OLD / "cert_first_moment.json").read_text())
    assert tuple(map(tuple, cert["pairs"])) == PAIRS
    weights = {}
    for row in cert["weights"]:
        fam, xs = row["family"], tuple(row["x"])
        assert fam in ("L", "G") and len(xs) == 4 and all(type(x) is int and 0 <= x < 16 for x in xs)
        assert (fam, xs) not in weights and row["den"] > 0
        weights[fam, xs] = Fraction(row["num"], row["den"])
    den = lcm(*(v.denominator for v in weights.values()))
    assert 4 * sum(abs(int(v * den)) for v in weights.values()) < 2**62
    labels, phases = sector()
    digits = DIGITS[labels]
    actions = pair_actions()
    # exp[member] - exp[image member] from bra and ket. Distinct orbits
    # never couple: L preserves each label and G acts by the second turn.
    adjust = {"L": phases - phases, "G": phases - np.roll(phases, -2, axis=1)}
    real = np.array([1, 0, -1, 0], dtype=np.int16)
    imag = np.array([0, 1, 0, -1], dtype=np.int16)
    score = np.zeros(len(labels), dtype=np.int64)
    with gzip.open(B6 / "primal.json.gz", "rt") as f:
        table, table_den, key, _ = decode_primal(json.load(f))
    mass, counts, wt_counts = Counter(), Counter(), Counter()
    for (fam, xs), v in weights.items():
        e = adjust[fam].copy()
        for j, x in enumerate(xs):
            e += actions[fam, x][digits[:, :, j]]
        e %= 4
        assert not np.any(imag[e].sum(axis=1))
        score += int(v * den) * real[e].sum(axis=1)
        w = physical(fam, xs)
        a = Fraction(table[key(w)], table_den)
        counts[fam, a] += 1
        mass[fam, a] += abs(v)
        wt_counts[fam, min(8 - w.count(0), 8 - w.count(4))] += 1
        if fam == "L":
            assert 0 < min(8 - w.count(0), 8 - w.count(4)) <= 4 and a == 0
        else:
            assert v > 0 and min(8 - w.count(0), 8 - w.count(4)) in (6, 7)
    assert max(score) <= -4 * den
    cost_terms = [(a, v) for (_, a), v in mass.items() if a and v]
    assert len(cost_terms) == 1
    a, v = cost_terms[0]
    assert v * v * a < 1
    print("consistent 4-cycles:", len(labels), "of", N // 4)
    print("compressed eigenvalue census:",
          {str(Fraction(int(k), 4 * den)): n for k, n in sorted(Counter(score).items())})
    for key in counts:
        print(f"{key[0]}: a={key[1]}, labels={counts[key]}, sum |d|={mass[key]}")
    print("counts by family and minimum translated weight:", dict(sorted(wt_counts.items())))
    print("squared box cost:", v * v * a, "< 1; PASS")


if __name__ == "__main__":
    main()

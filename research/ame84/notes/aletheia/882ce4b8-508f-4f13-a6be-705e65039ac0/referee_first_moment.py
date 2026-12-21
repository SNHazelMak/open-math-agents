"""Independent referee replay via computational columns and a symplectic Walsh transform."""
import gzip
import json
from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm

import numpy as np

from cert_verify import B6, HERE, OLD, decode_primal

WORDS = list(product(range(16), repeat=4))
PAIRS = ((0, 2), (4, 6), (1, 3), (5, 7))
ROT = (1, 2, 3, 0, 5, 6, 7, 4)
DELTA = 0x4444
RE, IM = (1, 0, -1, 0), (0, 1, 0, -1)


def pack(w):
    a, b, c, d = w
    return 4096*a + 256*b + 16*c + d


def column(t, j):
    # Direct tensor-product rule for I, X, Z, Y on each qubit.
    u = e = 0
    for bit, place in ((0, 1), (1, 0)):
        x, z, jj = (t >> bit) & 1, (t >> (bit + 2)) & 1, (j >> place) & 1
        u |= (x ^ jj) << place
        e += x*z + 2*z*jj
    return u, e % 4


def bell_images(op):
    # Work with unnormalized coefficient exponents of the four nonzero
    # entries of each Bell vector, not a Pauli multiplication phase table.
    bell = [{(row, j): e for j in range(4) for row, e in [column(t, j)]}
            for t in range(16)]
    reverse = {tuple(sorted(v.items())): (s, e)
               for s, w in enumerate(bell) for e in range(4)
               for v in [{k: (a+e) % 4 for k, a in w.items()}]}
    result = []
    for w in bell:
        v = {}
        for (a, b), e in w.items():
            i, j, f = op(a, b)
            v[i, j] = (e+f) % 4
        result.append(reverse[tuple(sorted(v.items()))])
    return result


def pair_pauli(u, v):
    def op(a, b):
        i, e = column(u, a)
        j, f = column(v, b)
        return i, j, e+f

    return bell_images(op)


def orbits():
    def twist_pair(a, b):
        i, e = column(4, b)
        return i, a, e

    swap = bell_images(twist_pair)
    placement = {p: (k, False) for k, p in enumerate(PAIRS)}
    placement.update({p[::-1]: (k, True) for k, p in enumerate(PAIRS)})
    route = [placement[ROT[a], ROT[b]] for a, b in PAIRS]
    assert all((PAIRS[k][0] in (0, 4)) == flip for k, flip in route)
    seen, retained = set(), []
    for seed in range(len(WORDS)):
        if seed in seen:
            continue
        s, e = seed, 0
        orbit = []
        for _ in range(4):
            assert s not in seen
            seen.add(s)
            orbit.append((s, e))
            digits = [None] * 4
            for t, (k, flip) in zip(WORDS[s], route, strict=True):
                digits[k], f = swap[t] if flip else (t, 0)
                e += f
            s, e = pack(digits), (e + 1) % 4
        assert s == seed
        assert orbit[2][0] == seed ^ DELTA
        if e == 0:
            retained.append(orbit)
    assert len(seen) == 65536 and len(retained) == 8192

    # Relabel to base-four computational words and count the character
    # projector trace directly, independent of the Bell basis.
    tr = [0] * 8
    for w in product(range(4), repeat=8):
        v, e = w, 0
        for k in range(8):
            if v == w:
                tr[k] += (-1)**e
            v = tuple(v[ROT.index(j)] for j in range(8))
            e += (v[0] >> 1) + (v[4] >> 1)
    assert sum(t*RE[k % 4] for k, t in enumerate(tr)) == 8 * len(retained)
    assert sum(t*IM[k % 4] for k, t in enumerate(tr)) == 0
    return retained


def kernel(shift):
    rows = [pair_pauli(x ^ shift, x) for x in range(16)]
    assert all(s == t ^ shift for row in rows for t, (s, _) in enumerate(row))
    ph = [[e for _, e in row] for row in rows]
    left, right = [p[0] for p in ph], [e - ph[0][0] for e in ph[0]]
    for u, v in product(range(16), repeat=2):
        b = ((u & (v >> 2)).bit_count() + ((u >> 2) & v).bit_count()) % 2
        assert (ph[u][v] - left[u] - right[v]) % 4 == 2*b
    return [sum(left[t] for t in w) % 4 for w in WORDS], [
        sum(right[t] for t in w) % 4 for w in WORDS]


def walsh(a):
    # Exact Python integers. Index the output by the symplectic character
    # rather than an ordinary binary scalar-product character.
    for k in range(16):
        step = 1 << k
        for start in range(0, len(a), step*2):
            for i in range(start, start+step):
                x, y = a[i], a[i+step]
                a[i], a[i+step] = x+y, x-y
    return [a[((i & 0x3333) << 2) | ((i & 0xCCCC) >> 2)] for i in range(len(a))]


def rotate(re, im, exponents):
    for i, e in enumerate(exponents):
        x, y = re[i], im[i]
        re[i], im[i] = ((x, y), (-y, x), (-x, -y), (y, -x))[e % 4]


def twice_adjust(basis, shift):
    out = [0] * len(WORDS)
    if shift:
        for orbit in basis:
            phase = dict(orbit)
            for u, e in orbit:
                out[u] = (e - phase[u ^ DELTA]) % 4
    return out


def read_table(path, nested=False):
    with gzip.open(path, "rt") as f:
        packet = json.load(f)
    raw = packet["primal"] if nested else packet
    a, d, key, _ = decode_primal(raw)
    return packet, a, d, key


def label(x, shift):
    w = [0] * 8
    for t, (a, b) in zip(x, PAIRS, strict=True):
        w[a], w[b] = t ^ shift, t
    return tuple(w)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    phases = orbits()
    with (OLD / "cert_first_moment.json").open() as f:
        weights = json.load(f)["weights"]
    entries = {(r["family"], pack(r["x"])): Fraction(r["num"], r["den"])
               for r in weights}
    assert len(entries) == len(weights) == 671
    scale = lcm(*(x.denominator for x in entries.values()))
    _, old, d_old, key_old = read_table(B6 / "primal.json.gz")
    p, new, d_new, key_new = read_table(HERE / "extended_primal.json.gz", nested=True)
    masses = [int(n) for n in p["p_num"]]
    divisor = int(p["p_den"])
    assert len(masses) == len(phases) and min(masses) >= 0 and sum(masses) == divisor
    p_bell = [0] * len(WORDS)
    for orbit, m in zip(phases, masses, strict=True):
        for u, _ in orbit:
            p_bell[u] = m
    score = [0] * len(WORDS)
    with np.load(OLD / "witness_class0_float.npz", allow_pickle=False) as old_float:
        for fam, shift in (("L", 0), ("G", 4)):
            left, right = kernel(shift)
            adjusted = [a+b for a, b in zip(right, twice_adjust(phases, shift), strict=True)]
            w = [int(scale*entries.get((fam, i), 0)) for i in range(len(WORDS))]
            im = [0] * len(WORDS)
            rotate(w, im, left)
            w, im = walsh(w), walsh(im)
            rotate(w, im, adjusted)
            score = [x+y for x, y in zip(score, w, strict=True)]
            assert all(sum(im[u] for u, _ in o) == 0 for o in phases)

            m, im = p_bell.copy(), [0] * len(WORDS)
            rotate(m, im, adjusted)
            m, im = walsh(m), walsh(im)
            rotate(m, im, left)
            assert not any(im)
            a_old = [old[key_old(label(x, shift))] for x in WORDS]
            a_new = [new[key_new(label(x, shift))] for x in WORDS]
            assert all(d_new*t*t <= a*(4*divisor)**2 for t, a in zip(m, a_new, strict=True))
            print(f"{fam}: all {len(m)} boxes verified, {sum(bool(t) for t in m)} nonzero moments")
            stored = old_float["a"+fam]
            assert np.array_equal(stored, np.array(a_old, dtype=float) / d_old)
            used = [i for f, i in entries if f == fam]
            counts = Counter(Fraction(a_old[i], d_old) for i in used)
            if fam == "L":
                assert counts == {Fraction(0): 95}
            else:
                assert counts == {Fraction(81747, 50000000000): 576}
                assert all(324*m[i] == -4*divisor for i in used)
                bsq = sum(abs(entries[fam, i]) for i in used)**2
                assert bsq*max(Fraction(float(stored[i])) for i in used) < 1
    census = Counter(Fraction(sum(score[u] for u, _ in o), 4*scale) for o in phases)
    assert census == {Fraction(-81): 128, Fraction(-33): 72, Fraction(-1): 7992}
    print("exact spectrum:", {str(k): n for k, n in sorted(census.items())})
    print("saved float aL/aG match the rational table rounded by its exporter; "
          "even the archived binary bounds give strict separation")

    w = (0, 4, 0, 0, 0, 5, 0, 1)
    kernels = [pair_pauli(w[a], w[b]) for a, b in PAIRS]
    owner = {u: (k, e) for k, o in enumerate(phases) for u, e in o}
    z = 0
    imaginary = off = 0
    for k, o in enumerate(phases):
        row = Counter()
        for u, e in o:
            images = [kn[t] for kn, t in zip(kernels, WORDS[u], strict=True)]
            v = pack(s for s, _ in images)
            if v not in owner:
                continue
            j, g = owner[v]
            h = (e-g+sum(f for _, f in images)) % 4
            row[j, 0] += RE[h]
            row[j, 1] += IM[h]
        z += masses[k]*row[k, 0]
        imaginary += masses[k]*row[k, 1]
        off += sum(j != k and bool(t) and bool(masses[k]*masses[j]) for (j, _), t in row.items())
    assert not imaginary and Fraction(z, 4*divisor) == Fraction(-1, 4608)
    assert new[key_new(w)] == 0 and off > 0
    print("outside-family diagonal example:", Fraction(z, 4*divisor),
          "; compression also has nonzero off-diagonal entries on occupied orbits")


if __name__ == "__main__":
    main()

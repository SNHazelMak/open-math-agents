"""Exact signed-permutation comparison and sparse contraction controls for S1."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import runpy

import numpy as np


SITES = range(8)
PI = (4, 3, 6, 7, 2, 1, 0, 5)


def sign(digit):
    return 1 if digit < 2 else -1


def advance(x):
    return (x[6], x[5], x[4], x[1], x[0], x[7], x[2], x[3])


def word_index(word):
    result = 0
    for digit in word:
        result = 4 * result + digit
    return result


def check_literal_twist(here):
    proof = runpy.run_path(str(here / "check_s1_claudeopus55_r1.py"))
    common = runpy.run_path(str(here.parent.parent / "l3-certified-53689d8c"
                                / "C3" / "c3_common_claudeopus55_r1.py"))
    source = np.arange(1, 4**8 + 1, dtype=np.int64)
    expected = np.zeros_like(source)
    destinations = tuple(SITES)
    signed_sites = set()
    powers = [(destinations, tuple(signed_sites))]
    for _ in SITES:
        signed_sites.symmetric_difference_update(destinations[:2])
        destinations = tuple(PI[s] for s in destinations)
        powers.append((destinations, tuple(sorted(signed_sites))))
    assert powers[4] == (tuple(SITES), tuple(SITES))
    assert powers[8] == powers[0]
    for n, x in enumerate(product(range(4), repeat=8)):
        y = x
        weight = 1
        for r, (positions, twists) in enumerate(powers[1:], 1):
            y = advance(y)
            weight *= sign(y[0]) * sign(y[1])
            formula_weight = 1
            for s in twists:
                formula_weight *= sign(y[s])
            assert weight == formula_weight
            assert tuple(y[s] for s in positions) == x
            if r == 1:
                expected[word_index(y)] = weight * (n + 1)
    assert np.array_equal(np.sort(np.abs(expected)), source)
    for script in (proof, common):
        assert np.array_equal(script["T_physical"](source), expected)
    print("exact: both cited T_physical implementations agree with the literal signed"
          " permutation on all 65,536 words; powers 1 through 8 checked")


def mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def evaluate(amplitudes, pairs, edges, loops=()):
    # Sum over supported ket words, then recover each bra word from the edge map.
    src = {(a, s) for a, s, _, _, _ in edges}
    dst = {(b, t) for _, _, b, t, _ in edges}
    ports = {(a, s) for a in range(pairs) for s in SITES}
    assert src == dst == ports and len(edges) == len(ports)
    assert all(e in (0, 1) for _, _, _, _, e in edges)
    loop_weight = 0 if 1 in loops else 4 ** len(loops)
    norm_sq = sum(r*r + i*i for r, i in amplitudes.values())
    real = imag = 0
    for words in product(amplitudes, repeat=pairs):
        bra = [[None] * 8 for _ in range(pairs)]
        weight = 1
        amp = (1, 0)
        for word in words:
            amp = mul(amp, amplitudes[word])
        for a, s, b, t, e in edges:
            digit = words[a][s]
            bra[b][t] = digit
            if e:
                weight *= sign(digit)
        for word in bra:
            z = amplitudes.get(tuple(word))
            if z is None:
                break
            amp = mul(amp, (z[0], -z[1]))
        else:
            real += weight * amp[0]
            imag += weight * amp[1]
    return tuple(Fraction(loop_weight * n, norm_sq ** pairs) for n in (real, imag))


def identity(a=0, b=0, sites=SITES):
    return [(a, s, b, s, 0) for s in sites]


def check_sewing():
    bell = {(a, a, b, b, c, c, d, d): (1, 0)
            for a, b, c, d in product(range(4), repeat=4)}
    for k in range(4, 8):
        spare = (0, 2, 4, 6)[:8-k]
        t, *extra = spare
        marked = [s for s in SITES if s not in spare]
        edges = (identity(sites=marked) + identity(sites=extra)
                 + identity(1, 1, (s for s in SITES if s != t))
                 + [(0, t, 1, t, 0), (1, t, 0, t, 0)])
        lhs = evaluate(bell, 2, edges)[0]
        rhs = Fraction(4)**(k-8) * evaluate(bell, 1, identity(), (0,) * len(extra))[0]
        assert lhs == rhs == Fraction(1, 4)
    assert evaluate(bell, 1, identity()) == evaluate(bell, 0, []) == (1, 0)

    # The marked odd sites leave a crossed 2-edge loop and a 3-edge open chain.
    other = (identity(sites=(1, 3, 5, 7)) + identity(1, 1, (0, 1, 2, 3, 5, 7))
             + [(0, 4, 0, 6, 1), (0, 6, 1, 6, 0), (1, 4, 0, 4, 1),
                (1, 6, 1, 4, 0)])
    spliced = identity(sites=(0, 1, 2, 3, 5, 7)) + [(0, 4, 0, 6, 0), (0, 6, 0, 4, 0)]
    for label in (0, 1):
        edges = other + [(0, 0, 0, 2, 1), (0, 2, 0, 0, 1 ^ label)]
        lhs = evaluate(bell, 2, edges, (0,))[0]
        rhs = evaluate(bell, 1, spliced, (0, label))[0] / 256
        assert lhs == rhs == (Fraction(1, 64) if label == 0 else 0)
    print("exact: sewing passes at k=4 through 8 and with a crossed internal"
          " two-edge loop, an open three-edge path, and a preexisting loop")

    nonflat = identity(sites=range(2, 8)) + identity(1, 1, range(2, 8))
    nonflat += identity(0, 1, (0, 1)) + identity(1, 0, (0, 1))
    lhs = evaluate(bell, 2, nonflat)[0]
    wrong_rhs = evaluate(bell, 1, identity())[0] / 16
    assert lhs == 1 and wrong_rhs == Fraction(1, 16)
    mismatched = identity(sites=(0, 2, 4, 5, 6, 7)) + [(0, 1, 0, 3, 0), (0, 3, 0, 1, 0)]
    assert evaluate(bell, 1, mismatched)[0] == Fraction(1, 4)
    twisted = identity(sites=range(1, 8)) + [(0, 0, 0, 0, 1)]
    assert evaluate(bell, 1, twisted)[0] == 0
    print("exact: invalid sewings detected for nonflat complements (1 vs 1/16),"
          " mismatched ports (1/4 vs 1), and nonidentity wires (0 vs 1)")


def check_rotation():
    x = (2, 1, 0, 3, 1, 0, 0, 1)
    amp = (1, 0)
    orbit = {}
    while x not in orbit:
        orbit[x] = amp
        x = advance(x)
        phase = sign(x[0]) * sign(x[1])
        amp = mul((0, phase), amp)
    assert len(orbit) == 4 and amp == orbit[x]

    dest = tuple(SITES)
    toggles = set()
    phases = ((1, 0), (0, -1), (-1, 0), (0, 1))
    controls = set()
    for r in range(8):
        inverse = tuple(dest.index(s) for s in SITES)
        for ket in (True, False):
            def contraction(port_map, label_sites):
                edges = [(0, port_map[s] if ket else s, 0, s if ket else port_map[s],
                          int(s in label_sites)) for s in SITES]
                return evaluate(orbit, 1, edges)

            target = phases[(r if ket else -r) % 4]
            assert contraction(inverse, toggles) == target
            if contraction(inverse, set()) != target:
                controls.add("omitted D")
            if contraction(dest, toggles) != target:
                controls.add("forward rewiring")
            if contraction(inverse, {s for s in SITES if inverse[s] in toggles}) != target:
                controls.add("new-port toggles")
        toggles.symmetric_difference_update(dest[:2])
        dest = tuple(PI[s] for s in dest)
    assert controls == {"omitted D", "forward rewiring", "new-port toggles"}
    print("exact: both ket/bra phases survive all powers on nonzero contractions;"
          " omitted D, forward rewiring, and new-port toggles each fail a control")


if __name__ == "__main__":
    check_literal_twist(Path(__file__).resolve().parent)
    check_sewing()
    check_rotation()

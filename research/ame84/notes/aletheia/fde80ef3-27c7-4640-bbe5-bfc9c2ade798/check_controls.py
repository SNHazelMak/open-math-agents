"""Use the team's actual pairing/backbone and phase-search code on a positive control."""
from fractions import Fraction
from collections import Counter
import itertools as it
import json
import sys

import numpy as np
from pysat.solvers import Solver

from check_census import HERE
from check_fourier import freq_masks, planes
from native_runtime import load


def hexacode():
    # omega^2 = omega+1, in the two-bit polynomial basis.
    W = [0, 2, 3, 1]
    words = []
    signs = []
    for a, b, c, y in it.product(range(4), repeat=4):
        labels = (y, b, c, a^b^c, a^W[b]^W[W[c]], a^W[W[b]]^W[c])
        words.append(sum(z << (2*i) for i, z in enumerate(labels)))
        signs.append((a & y).bit_count() % 2)
    return words, signs


def check_gram(words, phase):
    # Exact integer 64x64 Gram, independent of all block code and CNFs.
    assert len(phase) == len(words) == 256 and set(phase) <= {0, 1}
    for t in it.combinations(range(6), 3):
        if 0 not in t:
            continue
        comp = sorted(set(range(6)) - set(t))
        A = np.zeros((64, 64), dtype=np.int32)
        for w, s in zip(words, phase):
            def at(sites):
                return sum(((w >> (2*i)) & 3) << (2*j) for j, i in enumerate(sites))
            A[at(t), at(comp)] = 1-2*s
        assert np.array_equal(A @ A.T, 4*np.eye(64, dtype=np.int32))


def rational_gram(words, ph):
    for t in it.combinations(range(6), 3):
        if 0 not in t:
            continue
        mask = sum(3 << (2*i) for i in t)
        fibres = {}
        for w, v in zip(words, ph):
            fibres.setdefault(w & mask, {})[w & ~mask] = v
        assert len(fibres) == 64 and all(len(f) == 4 for f in fibres.values())
        for a, b in it.combinations(fibres.values(), 2):
            dif = Counter((a[j]-b[j]) % 1 for j in a.keys() & b.keys())
            assert all(dif[s] == dif[(s+Fraction(1, 2)) % 1] for s in dif)
    return 0


def main():
    solver = load()
    words, known = hexacode()
    check_gram(words, known)
    # Original code uses eight-bit cut masks and the threshold 128. Embed
    # six-party masks with two unused high bits equal to the last party bit;
    # complement and choice of one side of each cut are then unchanged.
    pl = {t | (192 if t & 32 else 0): p for t, p in planes(words, 6).items()}
    N = 256
    full = (1 << N) - 1
    ones = freq_masks(N)
    for name in ("phase", "pair", "backbone", "solve", "global_phase", "local_phase",
                 "characters"):
        mod = sys.modules[name]
        for k, v in (("N", N), ("ALL", full), ("ONES", ones)):
            if hasattr(mod, k):
                setattr(mod, k, v)
    solver.backbone.layout = lambda *_: pl
    a = solver.backbone.solve_row(None, {"conf": None}, True)
    assert isinstance(a, list)
    rel = solver.global_phase.fixed(a)
    assert solver.global_phase.check(rel, 8)[0]
    print("Known hexacode with one local binary Fourier transform: 256 words, all 10 Grams exact.")
    print("Team backbone accepted support;", len(rel), "global signed rectangles.", flush=True)
    # Establish a positive verdict, not merely consistency of a relaxation:
    # the team's inner solver, arbitrary 256 unknown sign bits, all 160 blocks.
    c, theta = solver.problem(pl, a, 64, 1, False)
    assert sum(1 for _ in solver.rooted_blocks(pl, 64)) == 160
    with Solver(name="cadical195", bootstrap_with=c.cnf) as sat:
        sat.conf_budget(300000)
        result = sat.solve_limited()
        if result is not True:
            raise RuntimeError(f"No candidate from positive control: {result!r}")
        model = set(sat.get_model())
    witness = [int(row[0] in model) for row in theta]
    check_gram(words, witness)
    print("Team phase search (no witness supplied):", c.n, "variables,", len(c.cnf),
          "clauses; recovered signs pass every physical Gram.")
    (HERE / "positive_phases.json").write_text(json.dumps(witness)+"\n")
    # Falsification control: one sign flipped on the same support must fail.
    witness[0] ^= 1
    try:
        check_gram(words, witness)
    except AssertionError:
        print("Single flipped coefficient rejected by independent cut check.")
    else:
        raise AssertionError("Corruption not detected")
    if "--circle" in sys.argv:
        # torus_setup computes M=4N internally. Only its hard-coded dimension
        # and the Python modulus change; the native solver and templates do not.
        cc = solver.characters
        native_setup = cc.setup
        cc.setup = lambda dim, nrel, rel: native_setup(8, nrel, rel)
        cc.M = 4*N
        status, e = cc.solve(pl, a, solver.rooted_blocks, 64, 30, 2,
                             lambda ph: rational_gram(words, ph), HERE / "positive_circle.json")
        print("Unrestricted circle control:", status, {k: v for k, v in e.items() if k != "phases_in_turns"})
        if status == "certified none":
            raise AssertionError("False exclusion of a known AME support")
        if status != "candidate with phases":
            raise RuntimeError(f"No candidate from unrestricted positive control: {status!r}")
        rational_gram(words, list(map(Fraction, e["phases_in_turns"])))
        (HERE / "positive_rational.json").write_text(json.dumps(e["phases_in_turns"])+"\n")


if __name__ == "__main__":
    main()

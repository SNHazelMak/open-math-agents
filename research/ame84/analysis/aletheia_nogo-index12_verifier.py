"""Audit the actual r5s2 search entry point and test Lemma C's class-count wording.

Run from ame84: py analysis\aletheia_nogo-index12_verifier.py
"""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from engine.core import Problem
from strategies import r5s2


def inspect_search():
    def log(record):
        if record.get("event") == "family_end":
            assert record["exhausted"] and record["fam_codes"] == record["fam_supports"] == 0
            print({k: record[k] for k in ("M", "types", "frames", "fam_codes", "fam_supports")
                   if k in record})
        elif record.get("event") == "done":
            assert record["n_fam_done"] == record["n_families"] == 5
            assert not record["n_timed_out"] and record["n_codes"] == 0
            print(f"r5s2.search: {record['n_fam_done']} exhausted families, "
                  f"{record['n_nodes']} total nodes, {record['n_codes']} codes")

    assert r5s2.search(Problem(8, 4), np.random.default_rng(5200), 300, log) is None


def witness_duplicates():
    # Load only the independent draft enumerator's functions, not its top-level runs.
    src = ROOT / "analysis" / "aletheia_nogo-index12_enum.py"
    scope = {}
    head, sep, _ = src.read_text(encoding="utf-8").partition("\nout = []\n")
    assert sep
    exec(compile(head, str(src), "exec"), scope)
    en = scope["enumerate_codes"]
    span = scope["span"]
    n, _, _, _, (codes, subs, keys) = en([2] * 7, 5, 5)
    assert n == 80
    blocks = [tuple(subs[x] for x in ch) for ch in codes]
    for i, source in enumerate(blocks):
        # Any three blocks span F2^5. Select five independent columns from the first three.
        coordinates, counts = {0: 0}, []
        for space in source[:3]:
            prev = len(coordinates)
            for x in sorted(space):
                if x not in coordinates:
                    coordinates.update({v ^ x: c + len(coordinates) for v, c in coordinates.items()})
            counts.append(len(coordinates).bit_length() - prev.bit_length())
        assert len(coordinates) == 32
        for j in range(i + 1, n):
            target = Counter(blocks[j])
            for p in permutations(range(7), 3):
                choices = [list(permutations(sorted(blocks[j][s] - {0}), cnt))
                           for s, cnt in zip(p, counts)]
                for parts in product(*choices):
                    images = [0]
                    for col in sum(parts, ()):
                        if col in images:
                            break
                        images += [x ^ col for x in images]
                    if len(images) < 32:
                        continue
                    T = tuple(images[coordinates[x]] for x in range(32))
                    assert len(span(T)) == 32
                    mapped = tuple(frozenset(T[x] for x in L) for L in source)
                    if Counter(mapped) == target:
                        print(f"Lemma C: distinct zero-based leaves {i}, {j} are equivalent.")
                        print(f"  Frame keys: {keys[i]}, {keys[j]}; "
                              f"column-space indexes: {codes[i]}, {codes[j]}")
                        print(f"  Linear map T on standard basis 1,2,4,8,16: "
                              f"{tuple(T[1 << b] for b in range(5))}")
                        pfull = []
                        for L in mapped:
                            pfull.append(next(k for k, R in enumerate(blocks[j])
                                              if R == L and k not in pfull))
                        print(f"  Source-to-target site permutation: {tuple(pfull)}")
                        return
    raise AssertionError("no equivalence witness")


if __name__ == "__main__":
    inspect_search()
    witness_duplicates()

"""Independent exact checks of C3's cut geometry and graph-witness claims."""
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "twisted-44-nogo-96644ba6" / "L3"))
from transport_verify_r1 import LABELS, PAIRS, SINGLES, matrix

A, B = (0, 4, 2, 6), (1, 3, 7, 5)
SITES = frozenset(range(8))
PI = {s: half[(p + 1) % 4] for half in (A, B) for p, s in enumerate(half)}
PI2 = {s: PI[PI[s]] for s in SITES}


def rep(cut):
    cut = frozenset(cut)
    return "".join(map(str, sorted(cut if 0 in cut else SITES - cut)))


def orbit(cut):
    result = set()
    for _ in range(4):
        result.add(rep(cut))
        cut = [PI[j] for j in cut]
    return min(result)


def move(word):
    return tuple(word[half[(p - 1) % 4]] for s in range(8)
                 for half in (A, B) if s in half for p in (half.index(s),))


def signs(word, sites):
    return (-1) ** sum(word[s] >> 1 for s in sites)


def cut_geometry():
    for word in product(range(4), repeat=8):
        y = move(word)
        z = move(y)
        assert tuple(z[PI2[s]] for s in range(8)) == word
        assert signs(y, (0, 1)) * signs(z, (0, 1)) == signs(z, (0, 4, 1, 3))
    print("All 65,536 signed destinations satisfy the T^2 formula.")
    by_delta = defaultdict(set)
    for sites in combinations(range(8), 4):
        cut = frozenset(sites)
        if {PI2[s] for s in cut} != SITES - cut:
            continue
        a, b = [next(p for p in range(4) if set(half) & cut ==
                     {half[p], half[(p + 1) % 4]}) for half in (A, B)]
        by_delta[(b - a) % 4].add(rep(cut))
    assert {d: min(cs) for d, cs in by_delta.items()} == {
        0: "0134", 1: "0136", 2: "0367", 3: "0145"}
    assert all(len(cs) == 2 and len({orbit(map(int, cs0)) for cs0 in cs}) == 1
               for cs in by_delta.values())
    print("16 oriented cuts, 8 after complement, 4 orbits with the claimed deltas.")
    assert orbit((0, 4, 5, 7)) == "0367"


def xor_span(rows):
    span = {0}
    for r in rows:
        span |= {r ^ s for s in span}
    return span


def graph_cuts():
    # The row Gram is, up to row signs, constant 1/256 on cosets of the
    # annihilator of the cross-cut neighborhood map, and zero elsewhere.
    cases = {(c,): s for c, s in SINGLES.items()} | PAIRS
    all_orbits = set()
    for bad, code in cases.items():
        rows = matrix(code)
        found = {}
        for sites in combinations(range(8), 4):
            if 0 not in sites:
                continue
            c = orbit(sites)
            all_orbits.add(c)
            row_bits = [2 * LABELS.index(s) + b for s in sites for b in (0, 1)]
            col_mask = 65535 ^ sum(1 << j for j in row_bits)
            cross_size = len(xor_span(rows[j] & col_mask for j in row_bits))
            e2 = 256 // cross_size - 1
            if e2:
                assert found.setdefault(c, e2) == e2
            if c == "0246":
                assert not e2
        expected = {c: 15 if c in {"0127", "0235"} else 3 for c in bad}
        assert found == expected
        print(f"Exact graph cut errors, nonzero: {found}")

    orbits = sorted(all_orbits - {"0246"})
    hits = []
    for count in range(len(orbits) + 1):
        for subset in combinations(orbits, count):
            selected = frozenset(subset)
            if all(selected.intersection(bad) for bad in cases) and not any(
                    hit <= selected for hit in hits):
                hits.append(selected)
    assert sorted(sorted(set(orbits) - hit) for hit in hits) == [
        ["0134", "0367"], ["0136", "0145"]]
    print("The only minimal hitting sets omit the two respective opposite pairs.")


def screening_logs():
    # The supplied all-start log omits two 0127 objectives, and the seed
    # repeats are not distinct (witness, objective) pairs.
    logs = ["0123", "0134+0145", "all"]
    controls, candidates, tiny = set(), set(), set()
    tiny_with_seed = set()
    for log in logs:
        key = None
        path = HERE / f"witness_screen_{log}_eps0.05_claudeopus55_r1.out"
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("start witness "):
                key = line.split()[2].rstrip(";")
            if key not in SINGLES:
                continue
            m = re.match(r"seed (\d+) (\S+)\s+F\(after chart 1\)=\S+ -> F=(\S+)", line)
            if m is None:
                continue
            seed, objective, f = m.groups()
            (candidates if objective in ("I0", "I1") else controls).add((key, objective))
            if float(f) < 1e-17:
                tiny.add((key, objective))
                tiny_with_seed.add((key, objective, seed))
    assert len(candidates) == 14 and not candidates.intersection(tiny)
    assert len(controls) == 26 and len(tiny) == 4 and len(tiny_with_seed) == 5
    print(f"Archived numerics: {len(tiny)}/{len(controls)} tested distinct singleton/control "
          f"pairs below 1e-17, {len(tiny_with_seed)} with seeds distinguished; "
          f"0/{len(candidates)} singleton/candidate pairs.")


if __name__ == "__main__":
    cut_geometry()
    graph_cuts()
    screening_logs()

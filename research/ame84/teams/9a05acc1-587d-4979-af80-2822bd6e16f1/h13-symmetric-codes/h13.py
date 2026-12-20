"""H13 prerequisite: exhaust all uniform local symplectic lifts, in exact arithmetic."""
import ast
from itertools import combinations, permutations
import json
import os
from pathlib import Path

os.environ["OMP_NUM_THREADS"] = os.environ["MKL_NUM_THREADS"] = "4"
TD = Path(__file__).resolve().parent
ROOT = TD.parents[2]
MODEL = ROOT / "notes/aletheia/36426e0b-0034-4477-afa5-8711502fdc9b/model.py"
PI = (4, 3, 6, 7, 2, 1, 0, 5)
R = (0, 3, 2, 1, 6, 7, 4, 5)


def span(rows):
    a = [0]
    for r in rows:
        a.extend([x ^ r for x in a])
    return set(a)


def pairing(x, y, n):
    mask = (1 << n) - 1
    return (((x & (y >> n)) ^ (y & (x >> n))) & mask).bit_count() % 2


def local(x, i):
    s = 2 * (7 - i)
    return ((x >> s) & 3) | (((x >> (16 + s)) & 3) << 2)


def image(x, perm, table):
    w = 0
    for i, j in enumerate(perm):
        y = table[local(x, i)]
        w |= ((y & 3) | ((y >> 2) << 16)) << (2 * (7 - j))
    return w


def sp4():
    v = (1, 2, 4, 8)
    pairs = list(combinations(range(4), 2))
    for cols in permutations(range(1, 16), 4):
        if all(pairing(cols[i], cols[j], 2) == pairing(v[i], v[j], 2) for i, j in pairs):
            tab = [0]
            for c in cols:
                tab += [x ^ c for x in tab]
            yield tab


def two_orbit_lifts(rows, tables):
    pivots = {}
    for w in rows:
        while w and w.bit_length() in pivots:
            w ^= pivots[w.bit_length()]
        if w:
            pivots[w.bit_length()] = w

    def residue(w):
        for b in sorted(pivots, reverse=True):
            if w & (1 << (b - 1)):
                w ^= pivots[b]
        return w

    mask = sum(3 << (2 * j) for j in (1, 3, 5, 7))
    mask |= mask << 16
    half = {}
    found = []
    for i, t in enumerate(tables):
        key = tuple(residue(image(x & mask, R, t)) for x in rows)
        half.setdefault(key, []).append(i)
    for j, t in enumerate(tables):
        key = tuple(residue(image(x & ~mask, R, t)) for x in rows)
        for i in half.get(key, ()):
            found.append([[tables[a][b] for b in (1, 2, 4, 8)] for a in (i, j)])
    return found


def controls():
    module = ast.parse(MODEL.read_text(encoding="utf-8"))
    gens = next(ast.literal_eval(s.value) for s in module.body if isinstance(s, ast.Assign)
                and any(isinstance(t, ast.Name) and t.id == "GENS" for t in s.targets))
    rows = [a | (b << 16) for a, b, _ in gens]
    S = span(rows)
    assert len(S) == 8192 and all(pairing(a, b, 16) == 0 for a in rows for b in rows)
    distance = min(sum(bool(local(x, i)) for i in range(8)) for x in S if x)
    assert distance >= 5
    assert all(image(x, PI, range(16)) in S for x in rows)
    tables = list(sp4())
    assert len(tables) == 720 and len({tuple(t) for t in tables}) == 720
    hist = [0] * (len(rows) + 1)
    survivors = []
    for t in tables:
        n = sum(image(x, R, t) in S for x in rows)
        hist[n] += 1
        if n == len(rows):
            survivors.append([t[j] for j in (1, 2, 4, 8)])
    result = dict(distance=distance, size=len(S), bare_pi=True, group_order=len(tables),
                  uniform_reflection_lifts=survivors, preserved_generator_histogram=hist,
                  even_odd_lifts=two_orbit_lifts(rows, tables))
    with (TD / "controls.jsonl").open("a", encoding="utf-8") as f:
        f.write(json.dumps(result) + "\n")
    return survivors


if __name__ == "__main__":
    if not controls():
        raise SystemExit(2)

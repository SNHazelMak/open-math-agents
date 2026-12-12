"""Independent physical-word audit of the draft's star and exhaustion certificates."""
from collections import Counter, defaultdict
from itertools import combinations, product
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
ZERO = "0" * 8
SIDES = tuple(combinations(range(8), 4))
FULL_MASK = (1 << 8) - 1
MASK = [sum(1 << i for i in side) for side in SIDES]


def diff(a, b):
    return sum(1 << i for i, (x, y) in enumerate(zip(a, b)) if x != y)


def project(word, side):
    return tuple(word[i] for i in side)


def overfull(words):
    return {(side, fibre) for side in SIDES
            for fibre, count in Counter(project(w, side) for w in words).items() if count > 2}


def rectangles(words):
    """Combine disjoint nonempty change masks and enumerate their cut extensions."""
    blocks, missing = set(), set()
    for a in words:
        changes = [(diff(a, b), b) for b in words - {a}]
        changes = [(d, b) for d, b in changes if d.bit_count() <= 4]
        for (u, b), (v, c) in combinations(changes, 2):
            if u & v:
                continue
            d = "".join(z if x == y else y for x, y, z in zip(a, b, c))
            if d not in words:
                missing.add(d)
                continue
            diag = tuple(sorted((tuple(sorted((a, d))), tuple(sorted((b, c))))))
            for side in MASK:
                if side & u == u and side & v == 0:
                    blocks.add((diag, min(side, FULL_MASK ^ side)))
    return blocks, missing


def central_star(words):
    star = {ZERO}
    opposites = Counter()
    for side in MASK:
        if not side & 1:
            continue
        a, = (w for w in words - {ZERO} if diff(ZERO, w) & side == 0)
        b, = (w for w in words - {ZERO} if diff(ZERO, w) & side == diff(ZERO, w))
        c = "".join(x if x != "0" else y for x, y in zip(a, b))
        star.update((a, b, c))
        opposites[c] += 1
    assert len(star) == 70 and star <= words
    assert Counter((diff(ZERO, w).bit_count(), n) for w, n in opposites.items()) == {
        (6, 2): 4, (7, 1): 24, (8, 1): 3
    }
    return star


def audit(words, case, half):
    assert not overfull(words)
    assert min(diff(a, b).bit_count() for a, b in combinations(words, 2)) == 3
    star = central_star(words)
    blocks, missing = rectangles(words)
    assert (len(words), len({d for d, _ in blocks}), len(blocks), len(missing),
            len(overfull(words | missing))) == {
        "symmetric": (110, 159, 163, 45, 260),
        "latin": (118, 127, 155, 100, 584),
        "closed": (118, 119, 155, 40, 160),
    }[case]
    graph = defaultdict(set)
    for (p, q), _ in blocks:
        graph[p].add(q)
        graph[q].add(p)
    assert all(not graph[a] & graph[b] for a in graph for b in graph[a])

    used = Counter(star)
    for twin in star:
        d = tuple(i for i, x in enumerate(twin) if x != "0")
        if len(d) != 3:
            continue
        e = tuple(i for i in range(8) if i not in d)
        p = project(twin, d)
        rows = [{project(w, e) for w in words if project(w, d) == prefix}
                for prefix in (("0",) * 3, p)]
        assert rows[0] == rows[1] and len(rows[0]) == 8
        for col in zip(*rows[0]):
            assert Counter(col) == Counter("00112233")
        old = {project(w, e) for w in star if project(w, d) == ("0",) * 3}
        new = rows[0] - old
        assert len(new) == 3 and all("0" not in row for row in new)
        used.update(w for w in words if project(w, d) in (("0",) * 3, p) and project(w, e) in new)
    assert set(used) == words and sum(used.values()) == 118
    assert Counter(used.values()) == ({1: 102, 2: 8} if case == "symmetric" else {1: 118})

    if case == "latin":
        assert len(half) == 29 and half <= words
        assert all((sum(w in half for w in a) - sum(w in half for w in b)) % 2 == 1
                   for (a, b), _ in blocks)
    else:
        prefix, x, y = {"symmetric": ("113", "03223", "22013"),
                        "closed": ("123", "02111", "20301")}[case]
        bare_blocks = {d for d, _ in rectangles(star)[0]}
        for a, b in combinations(("00000", x, y), 2):
            assert tuple(sorted((tuple(sorted(("000" + a, prefix + b))),
                                 tuple(sorted(("000" + b, prefix + a)))))) in bare_blocks
    print(case, "independent rectangle, fibre, class and phase checks passed")
    return star


def audit_bare(stars):
    for case, sides, corners, other, existing, forced in (
        ("symmetric", "0134", "33020030 33320112 03033030", "0124",
         "03303020 03313321", "03333112"),
        ("latin", "0345", "21211212 20311223 31202312", "0123",
         "30300303 30303010", "30302323"),
    ):
        star = stars[case]
        a, b, c = corners.split()
        cut = sum(1 << int(i) for i in sides)
        assert {a, b, c, *existing.split()} <= star and forced not in star
        assert diff(a, b) & cut == diff(a, c) & (FULL_MASK ^ cut) == 0
        assert "".join(y if x == z else z for x, y, z in zip(a, b, c)) == forced
        assert len({project(w, tuple(map(int, other))) for w in [forced, *existing.split()]}) == 1

    star = stars["closed"]
    blocks, missing = rectangles(star)
    assert not missing and len(blocks) == 67 and len({d for d, _ in blocks}) == 63
    known = {w[3:] for w in star if w.startswith("000")}
    twin, = (w[:3] for w in star if w[3:] == "00000" and "0" not in w[:3])
    raw = ["".join(w) for w in product("123", repeat=5)]
    capacity = [Counter("112233") - Counter(w[j] for w in known) for j in range(5)]
    first = [w for w in raw if all(capacity[j][b] for j, b in enumerate(w))]
    candidates = sorted(rows for rows in combinations(first, 3)
                        if all(Counter(c) == cap for c, cap in zip(zip(*rows), capacity)))
    assert len(candidates) == 81
    menu, one_round = [], []
    zero_count = 0
    for rows in candidates:
        zero = {"000" + a for a in rows}
        if overfull(star | zero):
            continue
        zero_count += 1
        add = zero | {twin + a for a in rows}
        joint = star | add
        if overfull(joint):
            continue
        menu.append(add)
        if not overfull(joint | rectangles(joint)[1]):
            one_round.append(len(menu) - 1)
    assert (zero_count, len(menu), one_round) == (32, 4, [2])

    g = (1, 5, 4, 2, 0, 6, 7, 3)
    def rotate(words):
        return {"".join(w[g.index(i)] for i in range(8)) for w in words}

    assert rotate(star) == star
    sets = [menu]
    for _ in range(7):
        sets.append([rotate(a) for a in sets[-1]])
    next_partials = [((), star)]
    for options in sets:
        next_partials = [(idx + (k,), partial | add) for idx, partial in next_partials
                         for k, add in enumerate(options) if not overfull(partial | add)]
    assert [idx for idx, _ in next_partials] == [(0,) * 8, (1,) * 8]
    assert [min(diff(a, b).bit_count() for a, b in combinations(s, 2))
            for _, s in next_partials] == [2, 3]
    forced_union = star.union(*(group[2] for group in sets))
    assert len(overfull(forced_union)) == 16
    assert {project(w, (0, 1, 2, 4)) for w in
            ("22203010", "22213133", "22223311")} == {tuple("2223")}
    assert {"22203010", "22213133", "22223311"} <= forced_union
    print("C: 81 candidates, 32 zero-side, 4 paired, two global cap passes, neither extendable")


def main():
    source = (HERE / "audit_words.py").read_text(encoding="utf-8")
    half = set(re.search(r'HALF = set\("""(.*?)"""', source, flags=re.S)[1].split())
    stars = {}
    for case in ("symmetric", "latin", "closed"):
        ws = json.loads((HERE / f"{case}_words.json").read_text(encoding="utf-8"))
        assert len(set(ws)) == len(ws)
        stars[case] = audit(set(ws), case, half)
    audit_bare(stars)


if __name__ == "__main__":
    main()

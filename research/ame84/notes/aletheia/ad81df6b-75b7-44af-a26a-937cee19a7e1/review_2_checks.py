"""Independent twin-class exhaustion and a closed eight-direction collision control."""

from collections import Counter
from itertools import combinations, permutations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SITES = tuple(range(8))
SIDES = tuple(combinations(SITES, 4))
CUTS = tuple(s for s in SIDES if 0 in s)
ZERO = "00000000"
PACKING = {
    (0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 4, 5),
    (1, 6, 7), (2, 3, 6), (2, 4, 7), (3, 5, 7),
}


def project(word, sites):
    return "".join(word[i] for i in sites)


def support(word):
    return tuple(i for i, ch in enumerate(word) if ch != "0")


def distance(x, y):
    return sum(a != b for a, b in zip(x, y))


def cap(words):
    for side in SIDES:
        keys = sorted(project(w, side) for w in words)
        if any(a == b for a, b in zip(keys, keys[2:])):
            return False
    return True


def meet(a, b):
    return any(x == y for x, y in zip(a, b))


def completion_counts(words, direction):
    rest = tuple(i for i in SITES if i not in direction)
    twin, = (w for w in words if support(w) == direction)
    q = project(twin, direction)
    k0 = {project(w, rest) for w in words if project(w, direction) == "000"}
    kq = {project(w, rest) for w in words if project(w, direction) == q}
    n = 8 - len(k0)
    if n == 0:
        completions = [set()]
    else:
        # In these samples each deficient column lacks one of each nonzero symbol.
        assert n == 3
        assert all(Counter(a[j] for a in k0) == Counter("00123") for j in range(5))
        cols = tuple(permutations("123"))
        completions = [
            set(map("".join, zip("123", *tail)))
            for tail in product(cols, repeat=4)
        ]

    def assemble(pat, ctx):
        by_site = dict(zip(direction, pat)) | dict(zip(rest, ctx))
        return "".join(by_site[i] for i in SITES)

    passed = passed_h = 0
    for extra in completions:
        u0 = k0 | extra
        assert all(Counter(a[j] for a in u0) == Counter("00112233") for j in range(5))
        remaining = set(u0)
        reached = set()
        while remaining:
            component = {remaining.pop()}
            while more := {b for b in remaining if any(meet(a, b) for a in component)}:
                component.update(more)
                remaining.difference_update(more)
            if component & kq:
                reached.update(component)
        if any(meet(a, b) for a, b in product(reached, kq - u0)):
            continue
        uq = kq | reached
        if len(uq) > 8 or any(max(Counter(a[j] for a in uq).values()) > 2 for j in range(5)):
            continue
        new = {assemble("000", a) for a in extra} | {assemble(q, a) for a in uq - kq}
        assert not new & words
        merged = words | new
        if cap(merged):
            passed += 1
            passed_h += all(distance(a, b) >= 3 for a in new for b in merged - {a})
    return len(completions), passed, passed_h


def check_completions():
    saved = json.loads((HERE / "witnesses_partial.json").read_text(encoding="utf-8"))
    expected = [
        [(1296, 5, 4), (1296, 8, 4), (1296, 6, 5), (1296, 0, 0),
         (1296, 3, 1), (1296, 0, 0), (1296, 0, 0), (1296, 2, 1)],
        [(1, 1, 1), (1, 1, 1), (1296, 0, 0), (1296, 2, 1),
         (1, 1, 1), (1296, 0, 0), (1296, 0, 0), (1, 1, 1)],
        [(1, 1, 1), (1, 1, 1), (1, 1, 1), (1296, 0, 0),
         (1, 1, 1), (1296, 0, 0), (1, 1, 1), (1, 1, 1)],
    ]
    for (name, literal), expectation in zip(saved.items(), expected, strict=True):
        words = set(literal)
        assert len(words) == len(literal) and cap(words)
        assert all(sum(project(w, s) == "0000" for w in words) == 2 for s in SIDES)
        assert all(distance(a, b) >= 3 for a, b in combinations(words, 2))
        assert {support(w) for w in words if len(support(w)) == 3} == PACKING
        actual = [completion_counts(words, d) for d in sorted(PACKING)]
        assert actual == expectation, (name, actual)
        print(name, "independent class counts:", actual)


def check_collision_control():
    words = set("""
        00000000 00011110 00020203 00103003 00130020 01002200 01100110 01132220
        02000022 10000220 10011000 10103223 11100000 11111110 11120203 12011022
    """.split())
    assert len(words) == 16 and cap(words)
    assert min(distance(a, b) for a, b in combinations(words, 2)) == 3
    directions = {support(w) for w in words if len(support(w)) == 3}
    assert directions == PACKING
    assert sum(not set(d) & set(e) for d, e in combinations(directions, 2)) == 4
    hits = set()
    for a, b, c in product(words, repeat=3):
        if len({a, b, c}) < 3:
            continue
        ab = {i for i in SITES if a[i] != b[i]}
        ac = {i for i in SITES if a[i] != c[i]}
        if not ab & ac and max(len(ab), len(ac)) <= 4:
            opposite = "".join(b[i] if i in ab else c[i] for i in SITES)
            assert opposite in words
            if a == ZERO and opposite == "11111110":
                hits.update(s for s in CUTS if
                            (ab <= set(s) and not ac & set(s)) or
                            (ac <= set(s) and not ab & set(s)))
    assert hits == {(0, 1, 2, 7), (0, 3, 4, 7)}, hits
    print("Closed 16-word (8,4) direction patch: repeated distance-7 opposite on", sorted(hits))


if __name__ == "__main__":
    check_completions()
    check_collision_control()

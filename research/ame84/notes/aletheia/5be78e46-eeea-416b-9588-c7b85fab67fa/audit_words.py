"""Reconstruct stars, context fibres, diagonal collisions, phases and forced corners from physical words."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
I = tuple(range(8))
SIDES = tuple(combinations(I, 4))
CUTS = tuple((s, tuple(i for i in I if i not in s)) for s in SIDES if s[0] == 0)
ZERO = "00000000"
HALF = set("""
00000000 00001333 00012012 00023120 00030201 00200121 00333100 01233001 01300202 02000013
02102030 02322002 03100330 03111003 10102200 10320013 11003103 13010230 13200000 20210300
20230022 21001020 22020320 23002202 30021000 30110031 30303010 31030110 32001301
""".split())


def proj(w, s):
    return "".join(w[i] for i in s)


def merge(a, b, s):
    return "".join(a[i] if i in s else b[i] for i in I)


def distance(a, b):
    return sum(x != y for x, y in zip(a, b))


def buckets(words, s):
    groups = defaultdict(list)
    for w in sorted(words):
        groups[proj(w, s)].append(w)
    return groups


def rectangles(words):
    blocks, missing, marks = defaultdict(list), defaultdict(list), Counter()
    for s, t in CUTS:
        rows, cols = buckets(words, s), buckets(words, t)
        assert all(len(group) <= 2 for group in (*rows.values(), *cols.values()))
        for w in sorted(words):
            r, c = rows[proj(w, s)], cols[proj(w, t)]
            if len(r) != 2 or len(c) != 2:
                continue
            u, = set(r) - {w}
            v, = set(c) - {w}
            out = merge(v, u, s)
            if out not in words:
                missing[out].append((s, w, u, v))
            elif w < min(u, v, out):
                diag = tuple(sorted((tuple(sorted((w, out))), tuple(sorted((u, v))))))
                blocks[diag].append(s)
                marks[s] += 1
    return blocks, missing, marks


def star_and_contexts(words):
    star = {ZERO}
    pairs = Counter()
    for l, r in CUTS:
        u, = (w for w in words - {ZERO} if proj(w, l) == "0000")
        v, = (w for w in words - {ZERO} if proj(w, r) == "0000")
        opp = merge(v, u, l)
        assert opp in words
        star.update((u, v, opp))
        pairs[opp] += 1
    assert Counter((distance(ZERO, w), m) for w, m in pairs.items()) == {(6, 2): 4, (7, 1): 24, (8, 1): 3}
    assert len(star) == 70
    used = Counter(star)
    classes = []
    for twin in sorted(w for w in star if distance(ZERO, w) == 3):
        d = tuple(i for i in I if twin[i] != "0")
        e = tuple(i for i in I if twin[i] == "0")
        pats = ("000", proj(twin, d))
        contexts = [{proj(w, e) for w in words if proj(w, d) == p} for p in pats]
        assert contexts[0] == contexts[1] and len(contexts[0]) == 8
        u = contexts[0]
        assert all(Counter(a[j] for a in u) == Counter("00112233") for j in range(5))
        old = {proj(w, e) for w in star if proj(w, d) == "000"}
        new = u - old
        assert len(old) == 5 and len(new) == 3 and all("0" not in a for a in new)
        def meet(x, y):
            return any(a == b for a, b in zip(x, y))
        reached = {"00000"}
        while more := {a for a in u - reached if any(meet(a, b) for b in reached)}:
            reached |= more
        assert reached == u
        for w in words:
            if proj(w, d) in pats and proj(w, e) in new:
                used[w] += 1
        classes.append((d, tuple(sorted(new))))
    assert len(classes) == 8 and len(used) == len(words) and sum(used.values()) == 118
    print("70-word star; eight exact paired eight-context classes. Label multiplicities:",
          dict(sorted(Counter(used.values()).items())))
    for d, new in sorted(classes):
        print(" ", "".join(map(str, d)), *new)
    unused = {w for w in words if distance(ZERO, w) == 8 and w not in pairs}
    slack = []
    for i in I:
        for b in "123":
            twins = sum(w[i] == b and distance(w, ZERO) == 3 for w in star)
            short_opp = sum(w[i] == b and w.count("0") == 4 and any(
                t.count("0") == 5 and all(x == "0" or y == "0" for x, y in zip(w, t))
                for t in star) for w in star)
            observed = sum(w[i] == b for w in unused)
            slack.append(2 + 4 * twins + short_opp - observed)
    print("central unused words present:", len(unused), "/ 30; 24 symbol upper-bound slacks:", slack)
    assert min(slack) >= 0 and len(unused) <= 30
    return star, classes


def check_phases(blocks, words):
    if HALF <= words:
        assert len(HALF) == 29
        assert all(sum(w in HALF for pair in b for w in pair) % 2 == 1 for b in blocks)
        print("internal phases: SOLVABLE; 29 half phases, all remaining phases zero")
        return "yes"
    # Three known shared contexts with an agreement on every pair. Check their actual blocks.
    for q, a, b in (("113", "03223", "22013"), ("123", "02111", "20301")):
        ctx = ("00000", a, b)
        if not all(p+w in words for p in ("000", q) for w in ctx):
            continue
        for u, v in combinations(ctx, 2):
            square = tuple(sorted((tuple(sorted(("000"+u, q+v))), tuple(sorted(("000"+v, q+u))))))
            assert square in blocks
        print(f"internal phases: INFEASIBLE; odd transport triangle for 000/{q}: {ctx}")
        return "no"
    raise AssertionError("No matching literal phase certificate")


def audit(words):
    assert all(len(w) == 8 and set(w) <= set("0123") for w in words)
    dmin = min(distance(a, b) for a, b in combinations(words, 2))
    cap = max(len(g) for s in SIDES for g in buckets(words, s).values())
    assert dmin >= 3 and cap <= 2
    print("physical words:", len(words), "minimum distance:", dmin, "maximum four-fibre:", cap)
    star, _ = star_and_contexts(words)
    blocks, missing, _ = rectangles(words)
    print("distinct internal blocks:", len(blocks), "cut marks:", sum(map(len, blocks.values())),
          "missing distinct corners:", len(missing), "open marks:", sum(map(len, missing.values())))
    adj = defaultdict(set)
    for a, b in blocks:
        adj[a].add(b)
        adj[b].add(a)
    triangles = sorted((a, b, c) for a in adj for b in adj[a] if a < b for c in adj[a] & adj[b] if b < c)
    print("diagonal triangles by active sites:", dict(Counter(distance(*a) for a, _, _ in triangles)))
    assert not triangles
    phase = check_phases(blocks, words)
    if phase == "no":
        print("bare core already has the same obstruction:")
        assert check_phases(rectangles(star)[0], star) == "no"
    forced = words | set(missing)
    conflicts = []
    for s in SIDES:
        for group in buckets(forced, s).values():
            if len(group) > 2:
                conflicts.append((s, group))
    print("one synchronous closure round:", len(forced), "physical words;", len(conflicts), "overfull fibres")
    if conflicts:
        s, group = min(conflicts, key=lambda x: (min(3, len(set(x[1]) - words)), x))
        group = sorted(group, key=lambda w: (w not in words, w))[:3]
        print("cap certificate:", s, *group)
        for w in group:
            if w not in words:
                print("  forced", w, "by", missing[w][0])
    return blocks, missing, adj


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", nargs="?", default="symmetric_words.json")
    args = parser.parse_args()
    literal = json.loads((HERE / args.name).read_text(encoding="utf-8"))
    assert len(set(literal)) == len(literal)
    audit(set(literal))

"""Exhaust completions of one twin of a literal bare star; no phases, distance or Latin cuts."""
from collections import Counter
from itertools import combinations, permutations, product
import json

from audit_words import CUTS, HERE, I, SIDES, ZERO, buckets, distance, merge, proj, rectangles

COMPACT = {
    "symmetric": ("00003223 00010301 00022013 00032330 00201210 03033030", "13112 21232 31121"),
    "latin": ("00001333 00012012 00023120 00030201 00201210 03033030", "13311 22223 31132"),
    "closed": ("00002111 00020301 00032230 00033013 00301310 02022020", "11122 13323 21232"),
}


def extract_star(words):
    star = {ZERO}
    for s, t in CUTS:
        u, = (w for w in words - {ZERO} if proj(w, s) == "0000")
        v, = (w for w in words - {ZERO} if proj(w, t) == "0000")
        star.update((u, v, merge(v, u, s)))
    assert len(star) == 70 and star <= words
    return star


def cap(words):
    return all(len(g) <= 2 for s in SIDES for g in buckets(words, s).values())


def candidates(star, twin):
    d = tuple(i for i in I if twin[i] != "0")
    e = tuple(i for i in I if i not in d)
    old = [proj(w, e) for w in star if proj(w, d) == "000"]
    assert len(old) == 5
    perms = []
    for j in range(5):
        counts = Counter(a[j] for a in old)
        assert counts["0"] == 2 and max(counts.values()) <= 2
        missing = [s for s in "123" for _ in range(2 - counts[s])]
        perms.append(sorted(set(permutations(missing))))
    choices = set()
    for columns in product(*perms):
        rows = tuple(sorted(map("".join, zip(*columns))))
        if len(set(rows)) == 3:
            choices.add(rows)
    return d, e, perms, sorted(choices)


def check(star, twin):
    d, e, perms, choices = candidates(star, twin)
    print(f"before tests D={d}: column-order counts {[len(p) for p in perms]}, "
          f"distinct unordered candidates {len(choices)}", flush=True)
    result = Counter()
    paired, survivors = [], []
    for rows in choices:
        def place(a, p):
            w = list(p)
            for i, b in zip(e, a):
                w[i] = b
            return "".join(w)
        zero = {place(a, ZERO) for a in rows}
        both = zero | {place(a, twin) for a in rows}
        if not cap(star | zero):
            continue
        result["zero cap"] += 1
        patch = star | both
        if not cap(patch):
            continue
        result["paired cap"] += 1
        paired.append(both)
        _, missing, _ = rectangles(patch)
        if not cap(patch | set(missing)):
            continue
        result["one-round cap"] += 1
        survivors.append((rows, both))
        if any(0 < distance(a, b) < 3 for a in patch | set(missing) for b in patch | set(missing)):
            continue
        result["one-round cap + H"] += 1
    print("counts:", dict(result), flush=True)
    return result, paired, survivors


def joint_census(star, paired, rotate):
    """All combinations, still counting distinct physical words even across class choices."""
    opts = [paired]
    for _ in range(7):
        opts.append([{rotate(w) for w in extra} for extra in opts[-1]])
    print("before joint search: choices", [len(x) for x in opts], "product", len(paired) ** 8)
    for k in (1, 2):
        mat = ["".join(str(int(cap(star | a | b))) for b in opts[k]) for a in paired]
        print("necessary pair matrix at offset", k, mat)
        assert mat == (["1111", "0100", "0100", "1001"] if k == 1 else ["1011", "1111", "0000", "0000"])
    for k in (0, 1):
        joint = star.union(*(group[k] for group in opts))
        dmin = min(distance(a, b) for a, b in combinations(joint, 2))
        assert cap(joint) and dmin == k + 2
        print(f"all-{k}: cap passes; minimum distance {dmin}")
    allwords = sorted(star | {w for k in opts for extra in k for w in extra})
    ids = {w: i for i, w in enumerate(allwords)}
    selects = [[[ids[w] for w in sorted(extra)] for extra in k] for k in opts]
    fibres = [[256*i + int(proj(w, s), 4) for i, s in enumerate(SIDES)] for w in allwords]
    masks = [sum(1 << j for j, v in enumerate(allwords) if 0 < distance(v, w) < 3) for w in allwords]
    load = bytearray(256 * len(SIDES))
    for w in star:
        for f in fibres[ids[w]]:
            load[f] += 1
    total = Counter()

    def rec(k, chosen, hd3):
        if k == 8:
            total["cap"] += 1
            total["cap + H"] += hd3
            return
        for option in selects[k]:
            mask = chosen
            ok_h = hd3
            added = []
            for i in option:
                if mask >> i & 1:
                    continue
                if any(load[f] == 2 for f in fibres[i]):
                    break
                added.append(i)
                ok_h &= not (mask & masks[i])
                mask |= 1 << i
                for f in fibres[i]:
                    load[f] += 1
            else:
                rec(k + 1, mask, ok_h)
            for i in added:
                for f in fibres[i]:
                    load[f] -= 1

    rec(0, sum(1 << ids[w] for w in star), True)
    print("exact joint counts:", dict(total))
    assert total == {"cap": 2, "cap + H": 1}
    return total


def main():
    rot = (1, 5, 4, 2, 0, 6, 7, 3)
    for name in ("symmetric", "latin", "closed"):
        words = set(json.loads((HERE / (name + "_words.json")).read_text()))
        star = extract_star(words)
        twin, = (w for w in star if w[:3].count("0") == 0 and w[3:] == "00000")
        rotated = {"".join(w[rot.index(i)] for i in I) for w in star}
        assert star == rotated
        rep, ctx = COMPACT[name]
        partners, extra = set(rep.split()), {p + a for p in ("000", twin[:3]) for a in ctx.split()}
        for _ in range(7):
            partners |= {"".join(w[rot.index(i)] for i in I) for w in partners}
            extra |= {"".join(w[rot.index(i)] for i in I) for w in extra}
        assert partners == {w for w in star if distance(w, ZERO) in (3, 4)}
        assert star | extra == words
        orbit = set()
        w = twin
        while w not in orbit:
            orbit.add(w)
            w = "".join(w[rot.index(i)] for i in I)
        assert orbit == {w for w in star if distance(w, ZERO) == 3}
        blocks, missing, _ = rectangles(star)
        enlarged = star | set(missing)
        conflicts = [(s, group) for s in SIDES for group in buckets(enlarged, s).values() if len(group) > 2]
        print(f"\n{name} bare star: {len(blocks)} distinct blocks, {sum(map(len, blocks.values()))} marks, "
              f"{len(missing)} distinct missing corners, {len(conflicts)} overfull fibres after one round")
        if conflicts:
            s, group = min(conflicts, key=lambda x: (-len(star & set(x[1])), x))
            line = sorted(group, key=lambda w: (w not in star, w))[:3]
            print("  fibre", s, line, "forced:", [(w, missing[w][0]) for w in line if w not in star])
        counts, paired, surviving = check(star, twin)
        if name == "closed":
            assert counts == {"zero cap": 32, "paired cap": 4, "one-round cap": 1, "one-round cap + H": 1}
            joint_census(star, paired, lambda w: "".join(w[rot.index(i)] for i in I))
            (rows, extra), = surviving
            print("unique one-round D=012 contexts:", *rows)
            union = set(star)
            for _ in range(8):
                union.update(extra)
                extra = {"".join(w[rot.index(i)] for i in I) for w in extra}
            over = [(s, group) for s in SIDES for group in buckets(union, s).values() if len(group) > 2]
            print("union of all forced choices:", len(union), "words,", len(over), "overfull fibres")
            assert len(over) == 16 and len(union) == 118
            print("  fibre", *over[0])


if __name__ == "__main__":
    main()

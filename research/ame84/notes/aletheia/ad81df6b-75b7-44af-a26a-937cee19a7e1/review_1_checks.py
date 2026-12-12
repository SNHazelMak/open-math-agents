"""Independent exact checks; run with Python 3.12 -B, without SAT."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
SITES = tuple(range(8))
SIDES = tuple(combinations(SITES, 4))
CUTS = tuple(s for s in SIDES if 0 in s)
ZERO = "00000000"


def project(word, sites):
    return "".join(word[i] for i in sites)


def support(word):
    return frozenset(i for i, c in enumerate(word) if c != "0")


def cap_failures(words):
    for side in SIDES:
        fibres = defaultdict(list)
        for word in sorted(words):
            fibres[project(word, side)].append(word)
        for group in fibres.values():
            if len(group) > 2:
                yield side, tuple(group)


def geometry(words):
    """Combine disjoint differences at each corner, independently of fibre tables."""
    words = set(words)
    blocks, missing = defaultdict(set), defaultdict(set)
    for x in sorted(words):
        diffs = {y: frozenset(i for i in SITES if x[i] != y[i])
                 for y in words - {x}}
        near = sorted(y for y in diffs if len(diffs[y]) <= 4)
        for y, z in combinations(near, 2):
            dy, dz = diffs[y], diffs[z]
            if dy & dz:
                continue
            w = "".join(z[i] if i in dz else y[i] for i in SITES)
            cut_marks = [s for s in CUTS
                         if (dy.issubset(s) and dz.isdisjoint(s))
                         or (dz.issubset(s) and dy.isdisjoint(s))]
            if w in words:
                diag = tuple(sorted((tuple(sorted((x, w))), tuple(sorted((y, z))))))
                blocks[diag].update(cut_marks)
            else:
                missing[w].update((x, y, z, s) for s in cut_marks)
    return blocks, missing


def exact_phase(rows, n):
    """Unimodular pair reduction, then check rational back-substitution."""
    original = [list(row) + [1] for row in rows]
    mat = [row[:] for row in original]  # RHS in units of one half.
    pivots = []
    k = 0
    for j in range(n):
        if k == len(mat):
            break
        for i in range(k+1, len(mat)):
            if not mat[i][j]:
                continue
            while mat[i][j]:
                q = mat[k][j] // mat[i][j]
                mat[k], mat[i] = mat[i], [a - q * b for a, b in zip(mat[k], mat[i])]
        if mat[k][j]:
            pivots.append(j)
            k += 1
    assert all(not any(row[:-1]) for row in mat[k:])
    if any(row[-1] % 2 for row in mat[k:]):
        return False
    phases = [Fraction(0)] * n
    for row, j in reversed(list(zip(mat[:k], pivots, strict=True))):
        phases[j] = (Fraction(row[-1], 2) - sum(a * b for a, b in zip(row[j+1:n], phases[j+1:]))) / row[j]
    assert all((sum(a*b for a, b in zip(r[:-1], phases)) - Fraction(r[-1], 2)).denominator == 1
               for r in original)
    return True


def rowvec(diag, ordered_words):
    positive, negative = diag
    return tuple((w in positive) - (w in negative) for w in ordered_words)


def component_profiles(edges):
    adj = defaultdict(set)
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    profiles = Counter()
    remaining = set(adj)
    while remaining:
        start = remaining.pop()
        seen, queue = {start: 0}, [start]
        for u in queue:
            for v in adj[u]:
                if v not in seen:
                    seen[v] = 1 - seen[u]
                    queue.append(v)
                assert seen[v] != seen[u]
        remaining.difference_update(seen)
        profiles[len(seen), sum(len(adj[u]) for u in seen)//2] += 1
    return profiles


def check_literal_obstructions():
    text = (HERE / "draft_1.md").read_text(encoding="utf-8")
    chunks = re.split(r"(?m)^#### Witness ", text)[1:]
    expected = [(10, 5, 6, 125, {(2, 1): 20}), (10, 5, 6, 105, {(2, 1): 12, (3, 2): 4}),
                (14, 7, 8, 1183, {(2, 1): 28}), (14, 7, 8, 1200, {(2, 1): 28})]
    for chunk, (n, b, seedsize, expected_count, transport) in zip(chunks, expected, strict=True):
        records = re.findall(r"\|(\*{0,2})(\d+)\1\|`([0-3]{8})`", chunk)
        word = {int(i): w for _, i, w in records}
        ordered = [word[i] for i in range(n)]
        bold = {word[int(i)] for mark, i, _ in records if mark}
        blocks, missing = geometry(ordered)
        assert not missing and not list(cap_failures(ordered)) and len(blocks) == b
        assert min(sum(a != b for a, b in zip(x, y)) for x, y in combinations(ordered, 2)) == (3 if n == 10 else 4)
        printed = re.findall(r"(?m)^\|\d+\|([\d, ]+)\|(\d+), (\d+)\|(\d+), (\d+)\|$", chunk)
        assert len(printed) == b
        signed = []
        for marks, a, d, c, e in printed:
            diag = ((word[int(a)], word[int(d)]), (word[int(c)], word[int(e)]))
            key = tuple(sorted(tuple(sorted(pair)) for pair in diag))
            assert blocks[key] == {tuple(int(i)-1 for i in s.strip()) for s in marks.split(",")}
            signed.append(rowvec(diag, ordered))
        assert all(sum(col) == 0 for col in zip(*signed)) and b % 2
        assert not exact_phase(signed, n)
        assert all(exact_phase(rs, n) for rs in combinations(signed, b-1))
        assert component_profiles(blocks) == {(2, 1): b}
        transport_edges = set()
        for (a, d), (c, e) in blocks:
            for p, q in ((c, e), (e, c)):
                for u, v in (((a, p), (q, d)), ((p, a), (d, q))):
                    transport_edges.add(tuple(sorted((u, v))))
        assert component_profiles(transport_edges) == transport
        corners = [set(sum(diag, ())) for diag in blocks]

        def closes(seed):
            known = set(seed)
            while new := set.union(set(), *(bs-known for bs in corners if len(bs-known) == 1)):
                known |= new
            return len(known) == n

        assert len(bold) == seedsize and closes(bold)
        assert not any(closes(s) for s in combinations(ordered, seedsize-1))
        assert sum(closes(s) for s in combinations(ordered, seedsize)) == expected_count
        print("literal obstruction:", chunk.splitlines()[0], b, "blocks,", expected_count, "minimum seeds")


def check_small_lower_bounds():
    def signed(s):
        return [rowvec(((s[0], x), tuple(set(s) - {s[0], x})), range(6)) for x in s[1:]]

    def allowed(a, b):
        ia, ib = ({i for i in range(6) if r[i]} for r in (a, b))
        common = ia & ib
        return ia != ib and (len(common) != 3 or not any(a[u] == a[v] and b[u] == b[v]
                                                          for u, v in combinations(common, 2)))

    census = Counter()
    for fourth in combinations(range(6), 4):
        for rs in product(*(signed(s) for s in ((0, 1, 2, 3), (0, 1, 4, 5), (2, 3, 4, 5), fourth))):
            if all(allowed(a, b) for a, b in combinations(rs, 2)):
                ok = exact_phase(rs, 6)
                census[ok] += 1
                assert ok or not all(exact_phase(sub, 6) for sub in combinations(rs, 3))
    assert census == {True: 336, False: 96}
    print("four-block lower bound:", dict(census))

    vertices = range(5)
    edges = tuple(combinations(vertices, 2))
    cyclic = frozenset((i, (i+d) % 5) for i in vertices for d in (1, 2))
    forms = {frozenset((p[i], p[j]) for i, j in cyclic) for p in permutations(vertices)}
    regular = set()
    for flips in product((0, 1), repeat=len(edges)):
        arc = frozenset(e[::(1 - 2*f)] for e, f in zip(edges, flips))
        if Counter(i for i, _ in arc) == dict.fromkeys(vertices, 2):
            regular.add(arc)
    assert regular == forms and len(regular) == 24
    switches = set()
    for bits in product((0, 1), repeat=5):
        remaining = set(cyclic)
        while remaining:
            start = e = next(iter(remaining))
            visited = set()
            cyc_len = 0
            while e in remaining:
                remaining.remove(e)
                i, j = e
                visited.add(j)
                cyc_len += 1
                step = (j-i) % 5
                e = (j, (j + (3-step if bits[j] else step)) % 5)
            assert e == start
            if cyc_len != len(visited):
                break
        else:
            switches.add(bits)
    assert len(switches) == 6 and {sum(b) for b in switches} == {0, 3}
    print("five-block lower bound: 24 labelled regular tournaments, six possible switch vectors")


def check_extensions():
    saved = json.loads((HERE / "witnesses_partial.json").read_text(encoding="utf-8"))
    expected = [(70, 31, 35, 0, 0, 0, 0), (94, 74, 95, 55, 0, 4, 12),
                (106, 100, 125, 99, 12, 6, 18)]
    for (name, ordered), (n, b, marks, opens, le4, k, hu) in zip(saved.items(), expected, strict=True):
        words = set(ordered)
        assert ZERO in words and len(words) == n == len(ordered)
        assert not list(cap_failures(words))
        assert min(sum(a != b for a, b in zip(x, y)) for x, y in combinations(ordered, 2)) == 3
        blocks, missing = geometry(words)
        assert len(blocks) == b and sum(map(len, blocks.values())) == marks
        assert sum(map(len, missing.values())) == opens
        assert sum(len(t) for w, t in missing.items() if len(support(w)) <= 4) == le4
        assert exact_phase([rowvec(diag, ordered) for diag in blocks], n)
        partners = {}
        for side in SIDES:
            partners[side], = (w for w in words - {ZERO} if support(w).issubset(side))
        opps, shorts = Counter(), set()
        for side in CUTS:
            comp = tuple(i for i in SITES if i not in side)
            a, c = partners[side], partners[comp]
            opp = "".join(a[i] if i in side else c[i] for i in SITES)
            assert opp in words
            opps[opp] += 1
            if len(support(c)) < 4 and len(support(a)) == 4:
                shorts.add(a)
            if len(support(a)) < 4 and len(support(c)) == 4:
                shorts.add(c)
        assert Counter((len(support(w)), m) for w, m in opps.items()) == {(6, 2): 4, (7, 1): 24, (8, 1): 3}
        unused = {w for w in words if "0" not in w and w not in opps}
        twins = {w for w in words if len(support(w)) == 3}
        assert len(twins) == 8
        assert len(unused) == hu
        for i in SITES:
            caps = [2 + 4*sum(w[i] == s for w in twins) + sum(w[i] == s for w in shorts) for s in "123"]
            assert sum(caps) == 30
            assert all(sum(w[i] == s for w in unused) <= c for s, c in zip("123", caps))
        complete = 0
        for twin in twins:
            d = support(twin)
            dc = tuple(i for i in SITES if i not in d)
            u, v = [{project(w, dc) for w in words if project(w, sorted(d)) == p}
                    for p in ("000", project(twin, sorted(d)))]
            if u != v or len(u) != 8:
                continue
            complete += 1
            for j in range(5):
                assert Counter(w[j] for w in u) == dict.fromkeys("0123", 2)
            edges = [(a, b) for a, b in combinations(u, 2) if any(x == y for x, y in zip(a, b))]
            assert component_profiles(edges) == {(8, len(edges)): 1}
        assert complete == k
        if not missing:
            check_e1_support_only(words, twins)
        else:
            forced = words | set(missing)
            failures = list(cap_failures(forced))
            assert failures
            side, group = failures[0]
            print(name, "one-round forced words:", len(missing), "cap failures:", len(failures),
                  "example:", side, group, [(w, min(missing[w])) for w in group if w in missing])
        print(name, "verified; distinct blocks / cut-marked blocks:", b, marks)


def check_e1_support_only(words, twins):
    d = (2, 4, 7)
    dc = tuple(i for i in SITES if i not in d)
    twin, = (w for w in twins if support(w) == set(d))
    profiles = [{project(w, dc) for w in words if project(w, d) == p}
                for p in ("000", project(twin, d))]
    assert profiles[0] == profiles[1] and len(profiles[0]) == 5
    assert "00000" in profiles[0]
    for j in range(5):
        assert {w[j] for w in profiles[0] if w != "00000"} == set("0123")
    survivors = set()
    for a in product("123", repeat=5):
        u, v = list(ZERO), list(twin)
        for i, s in zip(dc, a):
            u[i] = v[i] = s
        if not any(cap_failures(words | {"".join(u), "".join(v)})):
            survivors.add("".join(a))
    assert len(survivors) == 14 and not any(a[dc.index(3)] == "2" for a in survivors)
    print("E1, support only: 14 cap-compatible pairs among 243; none has symbol 2 at site 3")


if __name__ == "__main__":
    check_literal_obstructions()
    check_small_lower_bounds()
    check_extensions()

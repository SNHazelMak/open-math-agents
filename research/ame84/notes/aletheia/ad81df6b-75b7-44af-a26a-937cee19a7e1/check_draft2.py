"""Support-only checks for draft_2.md (standard library only; no SAT, no SDP, no phases).

Run from this directory:
  C:\\Users\\hazelmak\\AppData\\Local\\Programs\\PythonNuget312\\tools\\python.exe -B check_draft2.py

1. Distinct block equations versus cut-marked realizations on E1, E2, E3.
2. Lemma 5 (star saturation): every one of the 70 partner slots of 00000000 is filled.
3. Lemma 6 / Proposition 5: the exact twin-class completion test, which uses (S) alone
   (four-fibres of size exactly two, three-corner closure, four-fibre cap).  For each twin
   direction D at 00000000 it enumerates every admissible set of new zero-free contexts and
   applies the forced transport.  A class with zero survivors proves that the patch lies in
   no (S) support.  Survivor counts with the extra (H_d3) filter are reported separately.
4. The two forced-corner certificates for E2 and E3 printed in review_1.md.
5. All labelled r=8 direction packings form one S8-orbit (the encoder's named packing is WLOG).
6. The witness/certificate table lines of draft_2.md coincide with the reviewed draft_1.md.
"""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SITES = tuple(range(8))
SIDES = tuple(combinations(SITES, 4))
CUTS = tuple(s for s in SIDES if 0 in s)
ZERO = "00000000"


def proj(w, sites):
    return "".join(w[i] for i in sites)


def supp(w):
    return frozenset(i for i in SITES if w[i] != "0")


def dist(u, v):
    return sum(a != b for a, b in zip(u, v))


def fibre_counts(words):
    return {s: Counter(proj(w, s) for w in words) for s in SIDES}


def cap_ok_with(fib, new_words):
    """Fibre cap <= 2 for (old words with fibre counts fib) + new_words (assumed new and distinct)."""
    for s in SIDES:
        extra = Counter(proj(w, s) for w in new_words)
        for key, c in extra.items():
            if fib[s][key] + c > 2:
                return False
    return True


def blocks_and_marks(words):
    """Rectangles on each cut, via row/column fibres; returns distinct blocks and cut marks."""
    words = sorted(words)
    blocks = defaultdict(set)
    open_count = 0
    wset = set(words)
    for side in CUTS:
        comp = tuple(i for i in SITES if i not in side)
        rows, cols = defaultdict(list), defaultdict(list)
        for w in words:
            rows[proj(w, side)].append(w)
            cols[proj(w, comp)].append(w)
        for w in words:
            r, c = rows[proj(w, side)], cols[proj(w, comp)]
            if len(r) == 2 and len(c) == 2:
                w2 = r[1] if r[0] == w else r[0]
                w3 = c[1] if c[0] == w else c[0]
                w4 = "".join(w3[i] if i in side else w2[i] for i in SITES)
                if w4 in wset:
                    key = frozenset((frozenset((w, w4)), frozenset((w2, w3))))
                    blocks[key].add(side)
                else:
                    open_count += 1
    return blocks, open_count


def check_counts(saved):
    expected = {"E1_70w_self_closed": (70, 31, 35), "E2_94w_K4_zero_le4": (94, 74, 95),
                "E3_106w_K6": (106, 100, 125)}
    for name, words in saved.items():
        blocks, _ = blocks_and_marks(words)
        n, b, m = expected[name]
        assert len(words) == n and len(blocks) == b and sum(map(len, blocks.values())) == m
        multi = Counter(len(v) for v in blocks.values())
        print(f"{name}: {n} words, {b} distinct blocks, {m} cut-marked realizations; marks per block {dict(multi)}")


def star_saturated(words):
    """Lemma 5: each four-set S has exactly one nonzero word of W vanishing on S."""
    wset = set(words)
    for s in SIDES:
        hits = [w for w in wset if w != ZERO and all(w[i] == "0" for i in s)]
        if len(hits) != 1:
            return False
    return True


def completion_test(words, D, use_hd3=False):
    """Exact (S)-only twin-class completion test at x = 00000000 for twin direction D."""
    wset = set(words)
    fib = fibre_counts(wset)
    Dc = tuple(i for i in SITES if i not in D)
    twin, = (w for w in wset if supp(w) == frozenset(D))
    q = proj(twin, D)

    def word(dpat, ctx):
        out = ["0"] * 8
        for i, s in zip(D, dpat):
            out[i] = s
        for i, s in zip(Dc, ctx):
            out[i] = s
        return "".join(out)

    K0 = {proj(w, Dc) for w in wset if proj(w, D) == "000"}
    Kq = {proj(w, Dc) for w in wset if proj(w, D) == q}
    need = 8 - len(K0)
    # (F1): each symbol exactly twice per column of U0.  (F2): new contexts are zero-free.
    col_need = []
    for j in range(5):
        cnt = Counter(a[j] for a in K0)
        if any(v > 2 for v in cnt.values()) or cnt["0"] != 2:
            return 0, []
        col_need.append(sorted(s for s in "123" for _ in range(2 - cnt[s])))
    assert all(len(c) == need for c in col_need)
    candidate_sets = set()
    if need == 0:
        candidate_sets.add(frozenset())
    else:
        column_orders = [sorted(set(permutations(c))) for c in col_need]
        for choice in product(*column_orders):
            ctxs = ["".join(choice[j][k] for j in range(5)) for k in range(need)]
            if len(set(ctxs)) == need and not (set(ctxs) & K0):
                candidate_sets.add(frozenset(ctxs))
    survivors = []
    for N0 in sorted(candidate_sets, key=sorted):
        U0 = K0 | N0
        Uq = set(Kq)
        bad = False
        # (F3) transport closure in both directions; U0 is already complete.
        changed = True
        while changed and not bad:
            changed = False
            both = U0 & Uq
            for a in both:
                for b in U0 - Uq:
                    if any(x == y for x, y in zip(a, b)):
                        Uq.add(b)
                        changed = True
                for b in list(Uq - U0):
                    if any(x == y for x, y in zip(a, b)):
                        bad = True
        if bad or len(Uq) > 8:
            continue
        if any(v > 2 for j in range(5) for v in Counter(a[j] for a in Uq).values()):
            continue
        new = [word("000", a) for a in N0] + [word(q, a) for a in Uq - Kq]
        assert not any(w in wset for w in new)
        if not cap_ok_with(fib, new):
            continue
        if use_hd3:
            allw = list(wset) + new
            if any(0 < dist(u, v) < 3 for u in new for v in allw):
                continue
        survivors.append((tuple(sorted(N0)), tuple(sorted(Uq - Kq))))
    return len(candidate_sets), survivors


def check_completion(saved):
    for name, words in saved.items():
        assert star_saturated(words), name
        twins = sorted(tuple(sorted(supp(w))) for w in words if len(supp(w)) == 3)
        row = []
        for D in twins:
            ncand, surv = completion_test(words, D)
            _, surv_h = completion_test(words, D, use_hd3=True)
            row.append((D, ncand, len(surv), len(surv_h)))
        print(f"{name}: star saturated (all 70 partner slots filled); per twin class "
              "(D, candidate completions, (S)-survivors, (S)+(H_d3)-survivors):")
        for r in row:
            print("   ", r)
        yield name, row


def check_e1_d5_detail(words):
    """The reviewer's certificate as a special case of the completion test."""
    D = (2, 4, 7)
    Dc = tuple(i for i in SITES if i not in D)
    K0 = sorted(proj(w, Dc) for w in words if proj(w, D) == "000")
    col3 = Counter(a[Dc.index(3)] for a in K0)
    print("E1, D=(2,4,7): known contexts on sites", Dc, "=", K0, "; site-3 symbol counts", dict(col3))
    assert col3["2"] == 1 and "21020010" in words and "21322011" in words


def check_forced_corner_certificates(saved):
    certs = [("E2_94w_K4_zero_le4", (0, 3, 5, 6), ("12220113", "02200323", "13123111"), "03103321",
              ("03100111", "03100302")),
             ("E3_106w_K6", (0, 2, 3, 6), ("30103200", "00033230", "30100303"), "00030333",
              ("00032211", "00033230"))]
    for name, side, corners, forced, fibre in certs:
        words = set(saved[name])
        comp = tuple(i for i in SITES if i not in side)
        assert all(c in words for c in corners) and forced not in words
        # find the corner agreeing with the other two on opposite sides
        found = False
        for a, b, c in permutations(corners):
            if proj(a, side) == proj(b, side) and proj(a, comp) == proj(c, comp):
                w4 = "".join(c[i] if i in side else b[i] for i in SITES)
                found = w4 == forced
        assert found
        grp = sorted(w for w in words if proj(w, (0, 1, 2, 3)) == proj(forced, (0, 1, 2, 3)))
        assert tuple(grp) == tuple(sorted(fibre)), grp
        print(f"{name}: corners {corners} on side {side} force {forced}; fibre on (0,1,2,3) "
              f"already holds {grp} -> three words, cap violated")


def check_packing_orbit():
    """All labelled packings of eight 3-sets of 8 sites with pairwise intersection <= 1 form one S8-orbit."""
    triples = [frozenset(t) for t in combinations(SITES, 3)]
    found = []

    def rec(start, cur):
        if len(cur) == 8:
            found.append(frozenset(cur))
            return
        for i in range(start, len(triples)):
            if all(len(triples[i] & c) <= 1 for c in cur):
                rec(i + 1, cur + [triples[i]])

    rec(0, [])
    named = frozenset(frozenset(d) for d in [(0, 1, 2), (3, 5, 7), (0, 3, 4), (1, 6, 7),
                                             (0, 5, 6), (2, 4, 7), (1, 4, 5), (2, 3, 6)])
    orbit = {frozenset(frozenset(p[i] for i in d) for d in named) for p in permutations(SITES)}
    assert len(found) == 840 and set(found) == orbit
    assert sum(not (a & b) for a, b in combinations(named, 2)) == 4
    print("r=8 direction packings: 840 labelled, one S8-orbit containing the named DS_84 (q=4)")


def check_tables_unchanged():
    """The literal witness tables of draft_2.md coincide with those reviewed in draft_1.md."""
    import re
    pat = re.compile(r"(?m)^\|\*{0,2}\d+\*{0,2}\|`[0-3]{8}`.*$|^\|\d+\|[\d, ]+\|\d+, \d+\|\d+, \d+\|$")
    old = pat.findall((HERE / "draft_1.md").read_text(encoding="utf-8"))
    new = pat.findall((HERE / "draft_2.md").read_text(encoding="utf-8"))
    assert old and old == new, (len(old), len(new))
    print(f"witness and certificate tables: {len(new)} table lines identical in draft_1.md and draft_2.md")


if __name__ == "__main__":
    saved = json.loads((HERE / "witnesses_partial.json").read_text(encoding="utf-8"))
    check_packing_orbit()
    if (HERE / "draft_2.md").exists():
        check_tables_unchanged()
    check_counts(saved)
    results = dict(check_completion(saved))
    e1 = results["E1_70w_self_closed"]
    assert any(D == (2, 4, 7) and s == 0 for D, _, s, _ in e1)
    check_e1_d5_detail(saved["E1_70w_self_closed"])
    check_forced_corner_certificates(saved)
    print("ALL DRAFT-2 CHECKS PASSED")

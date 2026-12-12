"""Exact verification of Theorem 1, Proposition 1, and lower bounds of Theorems 2 and 3.

Pure Python exact arithmetic (no SAT solver, no floating point).
Run:
  C:\\Users\\hazelmak\\AppData\\Local\\Programs\\PythonNuget312\\tools\\python.exe -B check_distance_and_minblocks.py
"""

from collections import Counter
from itertools import combinations, permutations, product
import json
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "8b1a2379-587b-4fb2-99ec-b67fcb4221b4"))
import ame512_core as core


def check_theorem_1_and_calibration():
    # (a) Distance-1 exclusion under (S) + Lambda-bipartiteness:
    # m = |X| = |Y| >= 1, X in Z_4^7 with agr(w1, w2) <= 2 (so m <= 4^3 = 64 by Singleton on 3 sites).
    # Lower bound: 35 * 3 * m <= sum_{|P|=2, t} c_{P,t}^2 <= m(m-1) + 21*m = m^2 + 20m => m >= 85.
    assert comb(7, 3) * comb(3, 2) == 105
    assert comb(7, 2) == 21
    assert 105 - 20 == 85 > 4 ** 3

    # (b) Distance-2 exclusion under (S) + Lambda-bipartiteness:
    # m = |X| = |Y| >= 1, X in Z_4^6 with agr(w1, w2) <= 1 and agr(w, w') <= 3 for w in X, w' in Y.
    assert all(comb(t, 2) <= t for t in range(4))
    assert comb(6, 2) == 15
    # Lower bound: 15m <= sum_{i,s} c_{i,s}^2 <= m^2 + 5m => m >= 10.
    # Convexity bound: for each of 6 coordinates, min sum_{s=0}^3 c_s^2 for sum c_s = m is
    #   (m % 4) * (m // 4 + 1)^2 + (4 - m % 4) * (m // 4)^2.
    feasible_m = []
    for m in range(1, 30):
        min_sq = 6 * ((m % 4) * (m // 4 + 1) ** 2 + (4 - m % 4) * (m // 4) ** 2)
        upper = m * m + 5 * m
        lower = 15 * m
        if lower <= upper and min_sq <= upper:
            feasible_m.append(m)
    assert feasible_m == []
    # For m >= 11: 6 * (m^2 / 4) = 3/2 m^2 > m^2 + 5m since m > 10.
    assert 6 * 26 == 156 > 10 ** 2 + 5 * 10 == 150

    # (c) Calibration on (6, 4): the same distance-1 argument gives
    #   comb(5, 2) * 2 * m <= m(m-1) + 5m => 20m <= m^2 + 4m => m >= 16,
    #   and convexity 5 * (m^2 / 4) <= m^2 + 4m => m <= 16 (tight at m = 16!).
    assert comb(5, 2) * 2 - 4 == 16
    wpath = Path(__file__).resolve().parents[1] / "8b1a2379-587b-4fb2-99ec-b67fcb4221b4" / "witnesses.json"
    C64 = json.loads(wpath.read_text(encoding="utf-8"))["6,4"]["words_base_d_site0_least_significant"]
    D64 = [tuple(core.digits(w, 6, 4)) for w in C64]
    w0 = D64[0]
    d1_nb = [w for w in D64 if sum(a != b for a, b in zip(w0, w)) == 1]
    assert len(d1_nb) == 1
    diff_site = next(i for i in range(6) if w0[i] != d1_nb[0][i])
    a_sym, b_sym = w0[diff_site], d1_nb[0][diff_site]
    C_ab = sorted(
        {tuple(w[j] for j in range(6) if j != diff_site) for w in D64 if w[diff_site] == a_sym}
        & {tuple(w[j] for j in range(6) if j != diff_site) for w in D64 if w[diff_site] == b_sym}
    )
    adj = {u: set() for u in C_ab}
    for R in combinations(range(5), 2):
        buck = {}
        for u in C_ab:
            buck.setdefault(tuple(u[j] for j in R), []).append(u)
        for vs in buck.values():
            assert len(vs) == 2
            adj[vs[0]].add(vs[1])
            adj[vs[1]].add(vs[0])
    col = {}
    comps = []
    for s in C_ab:
        if s in col:
            continue
        col[s] = 0
        q = [s]
        part = [0, 0]
        while q:
            u = q.pop()
            part[col[u]] += 1
            for v in adj[u]:
                if v not in col:
                    col[v] = 1 - col[u]
                    q.append(v)
                else:
                    assert col[v] != col[u]
        comps.append(tuple(part))
    assert comps == [(16, 16)]
    print("Theorem 1 verified: a1=0 (85 > 64), a2=0 (10 > 9; m=10 gives 156 > 150).")
    print("Calibration on reviewed (6,4) witness: single bipartite C_ab component with (|X|, |Y|) = (16, 16).")


def check_proposition_1_a2_packings():
    full = (1 << 8) - 1
    sides = {v for v in range(1, full) if v.bit_count() == 4}
    cuts = [(v, full ^ v) for v in sorted(sides) if v < full ^ v]
    d2 = 0b00000011
    triples = [v for v in range(1, full) if v.bit_count() == 3 and (v & d2) == 0]
    assert len(triples) == 20
    cont_d2 = sum(1 << s for s in sides if (d2 & s) == d2)
    assert cont_d2.bit_count() == 15
    cont_t = [sum(1 << s for s in sides if (t & s) == t) for t in triples]

    counts = Counter()

    def visit(chosen, start, short_sides):
        r = len(chosen)
        q = sum(1 for a, b in combinations(chosen, 2) if (triples[a] & triples[b]) == 0)
        t_x = sum((short_sides >> v) & (short_sides >> vc) & 1 for v, vc in cuts)
        b_x = short_sides.bit_count()
        assert b_x == 15 + 5 * r
        assert t_x == 3 * r + 2 * q
        assert r <= 4
        counts[(r, q, t_x)] += 1
        for j in range(start, len(triples)):
            if all((triples[i] & triples[j]).bit_count() <= 1 for i in chosen):
                visit(chosen + (j,), j + 1, short_sides | cont_t[j])

    visit((), 0, cont_d2)
    assert sum(counts.values()) == 271
    assert counts == {(0, 0, 0): 1, (1, 0, 3): 20, (2, 0, 6): 90, (2, 1, 8): 10, (3, 0, 9): 120, (4, 0, 12): 30}
    print(f"Proposition 1 (a2=1): all {sum(counts.values())} local packings verified (a3 <= 4, B_x = 15+5a3, T_x = 3a3+2q).")
    print("  distribution (a3, q, T_x):", dict(sorted(counts.items())))


def check_theorem_2_B4_lower_bound():
    def all_signed_blocks(supp):
        a, b, c, d = supp
        return [tuple(1 if i in (p1, p2) else (-1 if i in supp else 0) for i in range(6))
                for p1, p2 in ((a, b), (a, c), (a, d))]

    def violates_lemma2(rA, rB):
        common = [i for i in range(6) if rA[i] != 0 and rB[i] != 0]
        if len(common) == 4:
            return True  # Lemma 2(a): identical 4-word support has identical diagonal pairing
        if len(common) == 3:
            for u, v in combinations(common, 2):
                if rA[u] == rA[v] and rB[u] == rB[v]:
                    return True  # Lemma 2(b): same diagonal pair + 3rd corner fixes 4th corner
        return False

    R1s = all_signed_blocks((0, 1, 2, 3))
    R2s = all_signed_blocks((0, 1, 4, 5))
    R3s = all_signed_blocks((2, 3, 4, 5))
    all_R4 = [r for supp in combinations(range(6), 4) for r in all_signed_blocks(supp)]

    tested = 0
    infeasible_total = 0
    minimal_4 = 0
    for r1 in R1s:
        for r2 in R2s:
            for r3 in R3s:
                for r4 in all_R4:
                    if any(violates_lemma2(a, b) for a, b in combinations((r1, r2, r3, r4), 2)):
                        continue
                    tested += 1
                    rows = [{j: v for j, v in enumerate(r) if v} for r in (r1, r2, r3, r4)]
                    verdict, _ = core.decide_phases(rows, 6)
                    if verdict == "INFEASIBLE":
                        infeasible_total += 1
                        if not any(core.decide_phases([rows[i] for i in sub], 6)[0] == "INFEASIBLE"
                                   for sub in combinations(range(4), 3)):
                            minimal_4 += 1
    assert minimal_4 == 0
    print(f"Theorem 2 (B=4 lower bound): tested {tested} Lemma-2-valid 4-block systems; "
          f"infeasible={infeasible_total} (all contain a 3-block sub-obstruction), minimal-4-block={minimal_4}.")


def check_theorem_3_twinfree_lower_bound():
    # 1. All 4^10 single-coordinate colorings of the unique regular tournament T_5 on 5 vertices:
    dir_edges = [(i, (i + 1) % 5) for i in range(5)] + [(i, (i + 2) % 5) for i in range(5)]
    de_idx = {e: k for k, e in enumerate(dir_edges)}
    t5_blocks = [(de_idx[(i, (i + 1) % 5)], de_idx[(i, (i + 2) % 5)],
                  de_idx[((i - 1) % 5, i)], de_idx[((i - 2) % 5, i)]) for i in range(5)]
    side_counts = Counter()
    for col in product(range(4), repeat=10):
        ok = True
        sides = []
        for p1, p2, m1, m2 in t5_blocks:
            if col[p1] == col[p2] or col[m1] == col[m2] or {col[p1], col[p2]} != {col[m1], col[m2]}:
                ok = False
                break
            sides.append(0 if col[p1] == col[m1] else 1)
        if ok:
            side_counts[tuple(sides)] += 1
    assert sum(side_counts.values()) == 132
    assert all(sum(s) in (0, 3) for s in side_counts)
    assert len(side_counts) == 6  # (0,0,0,0,0) and 5 cyclic shifts of (1,1,1,0,0)

    # 2. All 21 cycle decompositions of K_5 and all 243 diagonal pairings of K_5:
    edges_k5 = list(combinations(range(5), 2))
    e_k5_idx = {e: k for k, e in enumerate(edges_k5)}
    inc = [[e_k5_idx[(min(i, j), max(i, j))] for j in range(5) if j != i] for i in range(5)]
    pairings_per_v = [[((e[0], e[1]), (e[2], e[3])), ((e[0], e[2]), (e[1], e[3])), ((e[0], e[3]), (e[1], e[2]))]
                      for e in inc]
    cycles = []
    for length in (3, 4, 5):
        for verts in combinations(range(5), length):
            for perm in permutations(verts[1:]):
                cyc = (verts[0],) + perm
                if cyc[1] > cyc[-1]:
                    continue
                es = frozenset(e_k5_idx[(min(cyc[k], cyc[(k + 1) % length]),
                                         max(cyc[k], cyc[(k + 1) % length]))] for k in range(length))
                cycles.append((length, es))
    cycles = sorted(set(cycles), key=lambda x: (x[0], sorted(x[1])))
    all_e = frozenset(range(10))
    decomps = []
    c5 = [es for l, es in cycles if l == 5]
    for i, a in enumerate(c5):
        for b in c5[i + 1:]:
            if not (a & b) and (a | b) == all_e:
                decomps.append((a, b))
    c4 = [es for l, es in cycles if l == 4]
    c3 = [es for l, es in cycles if l == 3]
    for a in c4:
        for b in c3:
            if a & b:
                continue
            rem = all_e - a - b
            if rem in c3 and sorted(rem) > sorted(b):
                decomps.append((a, b, rem))
    assert len(decomps) == 21 and sum(len(d) == 2 for d in decomps) == 6 and sum(len(d) == 3 for d in decomps) == 15

    decomp_pairings = []
    for d in decomps:
        vp = []
        for i in range(5):
            groups = tuple(sorted(tuple(sorted(e for e in inc[i] if e in cyc))
                                  for cyc in d if any(e in cyc for e in inc[i])))
            vp.append(pairings_per_v[i].index(groups))
        decomp_pairings.append(tuple(vp))

    realizable = 0
    realizable_infeasible = 0
    for D in product(range(3), repeat=5):
        vecs = set()
        for vp in decomp_pairings:
            if any(vp[i] == D[i] for i in range(5)):
                continue
            vecs.add(tuple(0 if vp[i] == min({0, 1, 2} - {D[i]}) else 1 for i in range(5)))
        reachable = {(0, 0, 0, 0, 0)}
        for _ in range(8):
            reachable = {tuple(st[k] + v[k] for k in range(5))
                         for st in reachable for v in vecs
                         if all(st[k] + v[k] <= 4 for k in range(5))}
        if (4, 4, 4, 4, 4) in reachable:
            realizable += 1
            rows = [{p1: 1, p2: 1, m1: -1, m2: -1}
                    for i in range(5) for (p1, p2), (m1, m2) in (pairings_per_v[i][D[i]],)]
            if core.decide_phases(rows, 10)[0] == "INFEASIBLE":
                realizable_infeasible += 1
    assert realizable == 15 and realizable_infeasible == 0
    print(f"Theorem 3 (twin-free B=5,6 lower bound): all 4^10 T_5 columns checked -> 132 valid, "
          f"all switch sums in {{0,3}} (20 != 0 mod 3).")
    print(f"  All 21 K_5 cycle decompositions (6 of 5+5, 15 of 4+3+3) and all 243 diagonal pairings checked: "
          f"{realizable} balanced length-8 realizable, {realizable_infeasible} phase-infeasible.")


def main():
    check_theorem_1_and_calibration()
    check_proposition_1_a2_packings()
    check_theorem_2_B4_lower_bound()
    check_theorem_3_twinfree_lower_bound()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

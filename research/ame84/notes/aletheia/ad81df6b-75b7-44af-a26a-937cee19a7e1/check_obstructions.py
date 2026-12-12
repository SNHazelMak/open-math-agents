"""Stand-alone exact verifier for all four minimal parity-invisible phase obstructions.

Pure Python exact arithmetic (ZERO SAT solver calls, ZERO floating point).
Verifies:
  - kappa_10    : 10 words, 5 distinct blocks (6 cuts), d_min=3, D and Lambda both matchings, 6-word seed (125 seeds)
  - sigma_10    : 10 words, 5 distinct blocks (8 cuts), d_min=3, D matching, Lambda forest (four P_3s), 6-word seed (105 seeds)
  - tau_tf_14_1 : 14 words, 7 distinct blocks (7 cuts), d_min=4 (twin-free, K_7\\C_7), D and Lambda matchings, 8-word seed (1183 seeds)
  - tau_tf_14_2 : 14 words, 7 distinct blocks (7 cuts), d_min=4 (twin-free, K_7\\(C_3+C_4)), D and Lambda matchings, 8-word seed (1200 seeds)

Run:
  C:\\Users\\hazelmak\\AppData\\Local\\Programs\\PythonNuget312\\tools\\python.exe -B check_obstructions.py
"""

from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "8b1a2379-587b-4fb2-99ec-b67fcb4221b4"))
import ame512_core as core

FOUR_SETS = list(combinations(range(8), 4))
ALL_CUTS = [(S, tuple(i for i in range(8) if i not in S)) for S in FOUR_SETS if 0 in S]

PATCHES = [
    (
        "kappa_10 (K5-tournament, d_min=3)",
        [
            "00000000", "00202201", "11102101", "21002111", "00001111",
            "11111111", "21010010", "00211211", "11110000", "21212211",
        ],
        dict(n=10, distinct_blocks=5, cut_blocks=6, min_d=3, d_max_deg=1, l_max_deg=1,
             rank=4, min_seed=6, n_min_seeds=125, seed=(0, 1, 2, 3, 4, 5)),
    ),
    (
        "sigma_10 (twin-transport commutator, d_min=3)",
        [
            "00000000", "00010101", "01000011", "11100000", "11110101",
            "30113100", "30220100", "31103010", "31113111", "31220111",
        ],
        dict(n=10, distinct_blocks=5, cut_blocks=8, min_d=3, d_max_deg=1, l_max_deg=2,
             rank=4, min_seed=6, n_min_seeds=105, seed=(0, 1, 2, 3, 5, 6)),
    ),
    (
        "tau_tf_14_1 (twin-free K7\\C7, d_min=4)",
        [
            "00000000", "03320323", "01230002", "03121121", "02232232", "00001111", "02310233",
            "11111111", "12112230", "10002310", "11310313", "11110000", "13122320", "11232312",
        ],
        dict(n=14, distinct_blocks=7, cut_blocks=7, min_d=4, d_max_deg=1, l_max_deg=1,
             rank=6, min_seed=8, n_min_seeds=1183, seed=(0, 1, 2, 3, 4, 5, 6, 7)),
    ),
    (
        "tau_tf_14_2 (twin-free K7\\(C3+C4), d_min=4)",
        [
            "00000000", "11111111", "00001111", "11110000", "23200022", "00131133", "20100033",
            "03231122", "22002311", "01230100", "02032300", "21200111", "22132333", "13111022",
        ],
        dict(n=14, distinct_blocks=7, cut_blocks=7, min_d=4, d_max_deg=1, l_max_deg=1,
             rank=6, min_seed=8, n_min_seeds=1200, seed=(0, 1, 2, 4, 5, 6, 8, 9)),
    ),
]


def is_acyclic_and_bipartite(edges):
    adj = defaultdict(set)
    for u, v in edges:
        assert u != v
        adj[u].add(v)
        adj[v].add(u)
    col = {}
    comps = []
    acyclic = True
    for start in sorted(adj, key=str):
        if start in col:
            continue
        col[start] = 0
        q = [start]
        verts = [start]
        while q:
            u = q.pop()
            for v in adj[u]:
                if v not in col:
                    col[v] = 1 - col[u]
                    q.append(v)
                    verts.append(v)
                elif col[v] == col[u]:
                    return False, False, [], 0
        e_cnt = sum(len(adj[u]) for u in verts) // 2
        if e_cnt != len(verts) - 1:
            acyclic = False
        comps.append((len(verts), e_cnt))
    max_deg = max((len(ns) for ns in adj.values()), default=0)
    return True, acyclic, sorted(comps), max_deg


def verify_patch(name, word_strs, exp):
    n = len(word_strs)
    assert n == exp["n"] and len(set(word_strs)) == n
    assert all(len(s) == 8 and set(s) <= set("0123") for s in word_strs)
    W = [tuple(int(c) for c in s) for s in word_strs]
    w_idx = {w: i for i, w in enumerate(W)}

    # 1. Exact distance histogram
    dists = Counter(sum(a != b for a, b in zip(u, v)) for u, v in combinations(W, 2))
    assert min(dists) == exp["min_d"]

    # 2. 4-fibre cap <= 2 across all 70 four-sets
    for F in FOUR_SETS:
        cnt = Counter(tuple(w[j] for j in F) for w in W)
        assert max(cnt.values()) <= 2, f"4-fibre cap failed on {F}"

    # 3. Scan all 35 cuts for 3-corner closure and all internal blocks
    cut_blocks = []
    uniq_blocks = {}  # frozenset(4 words) -> (a, d, b, c, list_of_cuts) with diagonals {a,d},{b,c}
    for U, Uc in ALL_CUTS:
        Us = set(U)
        rows, cols = {}, {}
        for i, w in enumerate(W):
            rows.setdefault(tuple(w[j] for j in U), []).append(i)
            cols.setdefault(tuple(w[j] for j in Uc), []).append(i)
        assert max(len(v) for v in rows.values()) <= 2
        assert max(len(v) for v in cols.values()) <= 2
        for i1, w1 in enumerate(W):
            r = tuple(w1[j] for j in U)
            c = tuple(w1[j] for j in Uc)
            if len(rows[r]) == 2 and len(cols[c]) == 2:
                i2 = rows[r][0] if rows[r][1] == i1 else rows[r][1]
                i3 = cols[c][0] if cols[c][1] == i1 else cols[c][1]
                w4 = tuple(W[i3][j] if j in Us else W[i2][j] for j in range(8))
                assert w4 in w_idx, f"open rectangle on cut {U}: {i1},{i2},{i3}"
                i4 = w_idx[w4]
                if i1 == min(i1, i2, i3, i4):
                    cut_blocks.append((U, i1, i4, i2, i3))
                    key = frozenset((i1, i2, i3, i4))
                    if key not in uniq_blocks:
                        uniq_blocks[key] = (i1, i4, i2, i3, [U])
                    else:
                        # Lemma 2(a) check: same diagonal pairing on every realizing cut!
                        ea, ed, eb, ec, ulist = uniq_blocks[key]
                        assert {frozenset((i1, i4)), frozenset((i2, i3))} == {frozenset((ea, ed)), frozenset((eb, ec))}
                        ulist.append(U)
    assert len(cut_blocks) == exp["cut_blocks"]
    assert len(uniq_blocks) == exp["distinct_blocks"]

    # 4. Diagonal graph D and ordered transport graph Lambda (simple graphs on distinct blocks)
    d_edges = []
    l_edges = []
    ub_list = sorted(uniq_blocks.values(), key=lambda t: t[4][0])
    for (a, d, b, c, _) in ub_list:
        d_edges.append((frozenset((a, d)), frozenset((b, c))))
        for (x1, x2, y1, y2) in ((a, b, c, d), (b, a, d, c), (a, c, b, d), (c, a, d, b)):
            l_edges.append(((x1, x2), (y1, y2)))
    d_bip, d_acyc, d_comps, d_mdeg = is_acyclic_and_bipartite(d_edges)
    l_bip, l_acyc, l_comps, l_mdeg = is_acyclic_and_bipartite(l_edges)
    assert d_bip and d_acyc and d_mdeg == exp["d_max_deg"]
    assert l_bip and l_acyc and l_mdeg == exp["l_max_deg"]

    # 5. Exact integer phase certificate & strict minimality
    rows_mat = [{a: 1, d: 1, b: -1, c: -1} for (a, d, b, c, _) in ub_list]
    verdict, cert = core.decide_phases(rows_mat, n)
    assert verdict == "INFEASIBLE" and len(cert) == exp["distinct_blocks"]
    assert core.verify_infeasibility_certificate(rows_mat, n, cert)
    assert all(abs(v) == 1 for v in cert.values())
    # Check each word appears once positively and once negatively in the signed sum
    pos, neg = Counter(), Counter()
    for bi, coeff in cert.items():
        a, d, b, c, _ = ub_list[bi]
        if coeff == 1:
            pos.update((a, d)); neg.update((b, c))
        else:
            pos.update((b, c)); neg.update((a, d))
    assert pos == neg == Counter(range(n))
    # Strict minimality: every proper subset of blocks is phase-solvable
    for omit in range(len(ub_list)):
        v_sub, _ = core.decide_phases([rows_mat[i] for i in range(len(ub_list)) if i != omit], n)
        assert v_sub == "SOLVABLE"
    if n == 10:
        for sz in range(4, 10):
            for sub in combinations(range(n), sz):
                ss = set(sub)
                sub_rows = []
                lidx = {w: i for i, w in enumerate(sub)}
                for (a, d, b, c, _) in ub_list:
                    if {a, d, b, c} <= ss:
                        sub_rows.append({lidx[a]: 1, lidx[d]: 1, lidx[b]: -1, lidx[c]: -1})
                if len(sub_rows) >= 3:
                    assert core.decide_phases(sub_rows, sz)[0] == "SOLVABLE"

    # 6. Unsigned F_2 rank and exact generating seed count
    basis = {}
    fsets = [frozenset((a, d, b, c)) for (a, d, b, c, _) in ub_list]
    for fs in fsets:
        v = sum(1 << i for i in fs)
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
    assert len(basis) == exp["rank"] and n - len(basis) == exp["min_seed"]

    def closes(seed):
        seen = set(seed)
        chain = []
        while True:
            for bi, fs in enumerate(fsets):
                miss = fs - seen
                if len(miss) == 1:
                    w = next(iter(miss))
                    seen.add(w)
                    chain.append((bi + 1, w))
                    break
            else:
                return len(seen) == n, chain

    ok_seed, chain = closes(exp["seed"])
    assert ok_seed
    cnt_less = sum(1 for c in combinations(range(n), exp["min_seed"] - 1) if closes(c)[0])
    cnt_min = sum(1 for c in combinations(range(n), exp["min_seed"]) if closes(c)[0])
    assert cnt_less == 0 and cnt_min == exp["n_min_seeds"]

    print(f"=== {name} ===")
    print(f"  words={n}, min_d={min(dists)}, dists={dict(sorted(dists.items()))}")
    print(f"  4-fibre cap<=2, 0 open rects, {len(ub_list)} distinct blocks ({len(cut_blocks)} cut-realizations)")
    print(f"  D: acyclic bipartite, max_deg={d_mdeg}, comps={Counter(d_comps)}")
    print(f"  Lambda: acyclic bipartite, max_deg={l_mdeg}, comps={Counter(l_comps)}")
    print(f"  F2_rank={len(basis)}, min_seed={exp['min_seed']} ({cnt_min} valid seeds, 0 of size {exp['min_seed']-1})")
    print(f"  canonical seed (0-based): {exp['seed']} -> forcing chain (block_1based, word): {chain}")
    for bi, (a, d, b, c, ulist) in enumerate(ub_list):
        sgn = cert[bi]
        p_pair, n_pair = ((a, d), (b, c)) if sgn == 1 else ((b, c), (a, d))
        cstrs = ",".join("".join(str(j + 1) for j in U) for U in ulist)
        # Re-verify rectangle directly on the first cut
        U0 = ulist[0]
        assert all(W[p_pair[0]][j] == W[n_pair[0]][j] for j in U0) or all(W[p_pair[0]][j] == W[n_pair[1]][j] for j in U0)
        print(f"  row {bi+1}: cuts [{cstrs}] | +({p_pair[0]},{p_pair[1]}) -({n_pair[0]},{n_pair[1]})")


def main():
    for name, words, exp in PATCHES:
        verify_patch(name, words, exp)
    print("ALL FOUR OBSTRUCTIONS VERIFIED")


if __name__ == "__main__":
    main()

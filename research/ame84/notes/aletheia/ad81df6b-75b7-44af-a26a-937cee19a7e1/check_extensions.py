"""SAT size measurements, deterministic construction, and independent exact verification of partial extensions.

Run:
  C:\\Users\\hazelmak\\AppData\\Local\\Programs\\PythonNuget312\\tools\\python.exe -B check_extensions.py

Writes witnesses_partial.json in the same directory and independently re-verifies all saved witnesses
without relying on the SAT solver.
"""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import sys
import time

from pysat.solvers import Solver

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "8b1a2379-587b-4fb2-99ec-b67fcb4221b4"))
import ame512_core as core

FOUR_SETS = list(combinations(range(8), 4))
FS_IDX = {S: i for i, S in enumerate(FOUR_SETS)}
ALL_CUTS = [(S, tuple(i for i in range(8) if i not in S)) for S in FOUR_SETS if 0 in S]
CUT_IDX = [(FS_IDX[S], FS_IDX[Sc]) for S, Sc in ALL_CUTS]

DS_84 = [(0, 1, 2), (3, 5, 7), (0, 3, 4), (1, 6, 7), (0, 5, 6), (2, 4, 7), (1, 4, 5), (2, 3, 6)]
D_PAIRS_84 = [((0, 1, 2), (3, 5, 7)), ((0, 3, 4), (1, 6, 7)), ((0, 5, 6), (2, 4, 7)), ((1, 4, 5), (2, 3, 6))]
DISJ_84 = {d1: d2 for d1, d2 in D_PAIRS_84} | {d2: d1 for d1, d2 in D_PAIRS_84}
LONG_T_84 = [T for T in FOUR_SETS if not any(set(d) <= set(T) for d in DS_84)]
LONG_SET_84 = set(LONG_T_84)
LONG_CUTS_84 = [(S, tuple(i for i in range(8) if i not in S))
                for S in LONG_T_84 if 0 in S and tuple(i for i in range(8) if i not in S) in LONG_SET_84]
LONG_CUT_SIDES_84 = {S for pair in LONG_CUTS_84 for S in pair}

SHAPES = {
    (0, 0): [],
    (2, 1): [(0, 1, 2), (3, 4, 5)],
    (3, 2): [(0, 1, 2), (3, 4, 5), (3, 6, 7)],
    (4, 2): [(0, 1, 2), (3, 4, 5), (0, 3, 6), (1, 4, 7)],
    (5, 3): [(0, 1, 2), (3, 4, 5), (3, 6, 7), (0, 4, 6), (1, 5, 7)],
    (6, 3): [(0, 1, 2), (3, 5, 7), (0, 3, 4), (1, 6, 7), (0, 5, 6), (2, 4, 7)],
    (8, 4): DS_84,
}


def measure_untwinned_and_shapes():
    print("=== SAT Size Measurements (measured before any solving) ===")
    # 1. Untwinned (0,0) 106-word star (general H_d3 vs twin-free d_min >= 4 with Theorem 4 binary clauses)
    M = 70
    n_core = M * 4 * 3  # 840
    n_eq = sum(len(set(FOUR_SETS[a]) & set(FOUR_SETS[b])) for a, b in combinations(range(M), 2))
    n_same2 = sum(1 for a, b in combinations(range(M), 2) if len(set(FOUR_SETS[a]) & set(FOUR_SETS[b])) == 2)
    assert n_core == 840 and n_eq == 4760 and n_same2 == 1260

    c_onehot = 280 * 4
    c_eqdef = n_eq * 9  # 3 positive + 6 negative 3-clauses
    c_same2def = n_same2 * 3
    c_cap3z = 56 * 5 * 3 * 4  # 3360
    c_cap2z = 420 * 20        # 8400
    c_cap1z = 280 * 4         # 1120
    c_wnep = 70 * 34          # 2380
    c_hd3p = 560              # |T1&T2|=3
    c_d4p = 560 * 3           # forbid any 2 of 3 common
    c_hd3w = 595 * 28         # C(35,2)*C(8,6)
    c_d4w = 595 * 56          # C(35,2)*C(8,5)
    # Count exact 315 four-pair partition cuts and 1260 binary no-rectangle clauses (Theorem 4)
    n_quads = 0
    for U, Uc in ALL_CUTS:
        for A1 in combinations(U, 2):
            A2 = tuple(i for i in U if i not in A1)
            if A1 > A2:
                continue
            for B1 in combinations(Uc, 2):
                B2 = tuple(i for i in Uc if i not in B1)
                if B1 > B2:
                    continue
                n_quads += 1
    assert n_quads == 315
    c_bin_norect = n_quads * 4  # 1260
    c_rect_all = (5040 + 31500 + 5040) * 4  # 166320

    # General (H_d3) untwinned star (without 3-way w_S cap):
    gen_vars = n_core + n_eq
    gen_cls = c_onehot + c_eqdef + c_cap3z + c_cap2z + c_cap1z + c_wnep + c_hd3p + c_hd3w + c_rect_all
    # Twin-free (d_min >= 4) untwinned star (using Theorem 4 binary clauses, without 3-way w_S cap):
    tf_vars = n_core + n_eq + n_same2
    tf_cls = c_onehot + c_eqdef + c_same2def + c_cap3z + c_wnep + c_d4p + c_d4w + c_bin_norect
    print(f"  (0,0) untwinned 106w star (H_d3, eager w4-rect, no 3-way w_S cap): {gen_vars} vars, {gen_cls} clauses (not solved)")
    print(f"  (0,0) twin-free 106w star (d>=4, Theorem 4 binary norect=1260, no 3-way w_S cap): {tf_vars} vars, {tf_cls} clauses (not solved)")
    print(f"  Theorem 4 K_6 bound: 28 two-sets x >=6 disjoint matching pairs = >=168 active pairs across 315 four-pair cuts.")

    # 2. All 7 local star sizes 106 - 4r - q:
    print("  Local 35-cut star word counts (1 + r + a4 + d6 + d7 + d8 = 106 - 4r - q):")
    for (r, q), Ds in SHAPES.items():
        a4 = 70 - 5 * r
        d6 = q
        d7 = 5 * r - 4 * q
        d8 = 35 - 5 * r + 2 * q
        tot = 1 + r + a4 + d6 + d7 + d8
        unused_d8 = 6 + 4 * r - 2 * q
        assert tot == 106 - 4 * r - q
        assert d8 + unused_d8 == 41 - r
        print(f"    (r,q)=({r},{q}): star={tot:3d}w (1+{r}t+{a4}w4+{d6}d6+{d7}d7+{d8}d8), unused_d8={unused_d8:2d}")


def build_84_K_sat(K, add_sym=True, eager_all_wt4=False):
    """Exact SAT formulation for the (8,4) 70-word star + K complete 16-word twin classes (70 + 6K words)."""
    words_meta = [("twin", d) for d in DS_84] + [("w4", T) for T in LONG_T_84]
    twin_idx = {d: i for i, d in enumerate(DS_84)}
    w4_idx = {T: 8 + i for i, T in enumerate(LONG_T_84)}
    a5_idx = {}
    for k in range(K):
        dc = tuple(i for i in range(8) if i not in DS_84[k])
        for r in range(3):
            a5_idx[(k, r)] = len(words_meta)
            words_meta.append(("a5", dc))

    nxt = 1
    x = {}
    for wi, (_, supp) in enumerate(words_meta):
        for i in supp:
            for s in (1, 2, 3):
                x[(wi, i, s)] = nxt
                nxt += 1
    clauses = []
    for wi, (_, supp) in enumerate(words_meta):
        for i in supp:
            vs = [x[(wi, i, s)] for s in (1, 2, 3)]
            clauses.append(vs)
            for a, b in combinations(vs, 2):
                clauses.append([-a, -b])
    eq = {}

    def get_eq(w1, w2, i):
        nonlocal nxt
        if w1 == w2:
            return 0
        key = (w1, w2, i) if w1 < w2 else (w2, w1, i)
        if key not in eq:
            v = nxt
            nxt += 1
            eq[key] = v
            for s in (1, 2, 3):
                a, b = x[(w1, i, s)], x[(w2, i, s)]
                clauses.append([-a, -b, v])
                clauses.append([-a, b, -v])
                clauses.append([a, -b, -v])
        return eq[key]

    if add_sym:
        # 100% WLOG independent per-site permutations of {1,2,3} fixing 0^8
        for i in (0, 1, 2):
            clauses.append([x[(twin_idx[(0, 1, 2)], i, 1)]])
        clauses.append([x[(w4_idx[(0, 1, 4, 6)], 0, 2)]])
        clauses.append([x[(w4_idx[(0, 1, 4, 6)], 1, 2)]])
        clauses.append([x[(w4_idx[(0, 2, 4, 6)], 2, 2)]])
        for i in (3, 5, 7):
            clauses.append([x[(twin_idx[(3, 5, 7)], i, 1)]])
        clauses.append([x[(w4_idx[(3, 4, 6, 7)], 3, 2)]])
        clauses.append([x[(w4_idx[(3, 4, 5, 6)], 5, 2)]])
        clauses.append([x[(w4_idx[(4, 5, 6, 7)], 7, 2)]])
        clauses.append([x[(w4_idx[(4, 5, 6, 7)], 4, 1)]])
        clauses.append([x[(w4_idx[(3, 4, 6, 7)], 4, 2)]])
        clauses.append([x[(w4_idx[(4, 5, 6, 7)], 6, 1)]])
        clauses.append([x[(w4_idx[(3, 4, 6, 7)], 6, 2)]])

    for k, d in enumerate(DS_84):
        dc = tuple(i for i in range(8) if i not in d)
        dp = DISJ_84[d]
        b_words = [twin_idx[dp]] + [w4_idx[tuple(i for i in dc if i != e)] for e in dp]
        for e in dc:
            nz = [wi for wi in b_words if e in words_meta[wi][1]]
            for a, b in combinations(nz, 2):
                for s in (1, 2, 3):
                    clauses.append([-x[(a, e, s)], -x[(b, e, s)]])
        if k < K:
            a_words = [a5_idx[(k, r)] for r in range(3)]
            for r in range(3):
                clauses.append([x[(a_words[r], dc[0], r + 1)]])
            for e in dc:
                for a, b in combinations(a_words, 2):
                    for s in (1, 2, 3):
                        clauses.append([-x[(a, e, s)], -x[(b, e, s)]])
            for aw in a_words:
                for bw in b_words:
                    for trip in combinations(words_meta[bw][1], 3):
                        clauses.append([-get_eq(aw, bw, i) for i in trip])

    sym = [("zero", tuple(None for _ in range(8)))]
    for wi, (kind, supp) in enumerate(words_meta):
        sym.append((kind, tuple(wi if i in supp else None for i in range(8))))
    idx_d6 = len(sym)
    for d1, d2 in D_PAIRS_84:
        i1, i2 = twin_idx[d1], twin_idx[d2]
        sym.append(("d6", tuple(i1 if i in d1 else (i2 if i in d2 else None) for i in range(8))))
    idx_d7 = len(sym)
    for d in DS_84:
        id_ = twin_idx[d]
        dc = tuple(i for i in range(8) if i not in d)
        dp = DISJ_84[d]
        for e in dp:
            T = tuple(i for i in dc if i != e)
            it = w4_idx[T]
            sym.append(("d7", tuple(id_ if i in d else (it if i in T else None) for i in range(8))))
    idx_d8 = len(sym)
    for S, Sc in LONG_CUTS_84:
        i1, i2 = w4_idx[S], w4_idx[Sc]
        sym.append(("d8", tuple(i1 if i in S else i2 for i in range(8))))
    idx_w8 = len(sym)
    for k in range(K):
        d = DS_84[k]
        id_ = twin_idx[d]
        for r in range(3):
            ia = a5_idx[(k, r)]
            sym.append((f"w8_{k}_{r}", tuple(id_ if i in d else ia for i in range(8))))
    N = len(sym)

    def wm(w1, w2, i):
        a, b = w1[i], w2[i]
        if a is None and b is None:
            return True
        if a is None or b is None:
            return False
        return True if a == b else get_eq(a, b, i)

    same_w8 = {}
    for a_i in range(idx_d8, N):
        wa = sym[a_i][1]
        for b_i in range(a_i + 1, N):
            if (a_i >= idx_w8 and b_i >= idx_w8 and (a_i - idx_w8) // 3 == (b_i - idx_w8) // 3) or (
                a_i < idx_w8 and b_i < idx_w8
            ):
                same_w8[(a_i, b_i)] = False
                continue
            wb = sym[b_i][1]
            v = nxt
            nxt += 1
            same_w8[(a_i, b_i)] = v
            ms = [wm(wa, wb, i) for i in range(8)]
            ant = []
            for m in ms:
                if m is True:
                    continue
                clauses.append([-v, m])
                ant.append(-m)
            clauses.append(ant + [v])
            for sub in combinations(range(8), 6):
                clauses.append([-ms[i] for i in sub if ms[i] is not True] + [v])

    def get_sw8(a, b):
        if a < idx_d8 or b < idx_d8:
            return False
        return same_w8[(a, b) if a < b else (b, a)]

    # H_d3
    for a_i in range(N):
        wa = sym[a_i][1]
        for b_i in range(a_i + 1, N):
            if a_i >= idx_d8 and b_i >= idx_w8:
                continue
            wb = sym[b_i][1]
            if sum(1 for i in range(8) if (wa[i] is None) != (wb[i] is None)) > 2:
                continue
            for sub in combinations(range(8), 6):
                lits = []
                ok = True
                for i in sub:
                    m = wm(wa, wb, i)
                    if m is False:
                        ok = False
                        break
                    if m is not True:
                        lits.append(-m)
                if ok:
                    clauses.append(lits)

    # 3-site twin-class exclusions
    in_Tk = [set() for _ in range(8)]
    for k, d in enumerate(DS_84):
        in_Tk[k].add(1 + k)
        for pi, (d1, d2) in enumerate(D_PAIRS_84):
            if d in (d1, d2):
                in_Tk[k].add(idx_d6 + pi)
        for e_i in range(3):
            in_Tk[k].add(idx_d7 + 3 * k + e_i)
        if k < K:
            for r in range(3):
                in_Tk[k].add(idx_w8 + 3 * k + r)
        yk_sym = sym[1 + k][1]
        for wi in range(idx_d8):
            if wi in in_Tk[k]:
                continue
            ws_ = sym[wi][1]
            lits = []
            ok = True
            for i in d:
                m = wm(ws_, yk_sym, i)
                if m is False:
                    ok = False
                    break
                if m is not True:
                    lits.append(-m)
            if ok:
                clauses.append(lits)
        if k < K:
            dc = tuple(i for i in range(8) if i not in d)
            e0 = dc[0]
            for wi in range(idx_d8, N):
                if wi in in_Tk[k]:
                    continue
                ws_ = sym[wi][1]
                ant_d = []
                ok = True
                for i in d:
                    m = wm(ws_, yk_sym, i)
                    if m is False:
                        ok = False
                        break
                    if m is not True:
                        ant_d.append(-m)
                if not ok:
                    continue
                for r in range(3):
                    wkr = sym[idx_w8 + 3 * k + r][1]
                    lit_e0 = -x[(ws_[e0], e0, r + 1)]
                    for e in dc[1:]:
                        me = wm(ws_, wkr, e)
                        if me is not True:
                            clauses.append(ant_d + [lit_e0] + ([me] if me is not False else []))

    # Opposite != p_U on U
    for ti, U in enumerate(LONG_T_84):
        pw_idx = 9 + ti
        wu = sym[pw_idx][1]
        for oi in range(idx_d6, N):
            wo = sym[oi][1]
            if all(wo[i] == pw_idx - 1 for i in U):
                continue
            lits = []
            ok = True
            for i in U:
                m = wm(wo, wu, i)
                if m is False:
                    ok = False
                    break
                if m is not True:
                    lits.append(-m)
            if not ok:
                continue
            if oi >= idx_w8 and U in LONG_CUT_SIDES_84:
                cut_i = next(ci for ci, (S, Sc) in enumerate(LONG_CUTS_84) if U in (S, Sc))
                lits.append(get_sw8(oi, idx_d8 + cut_i))
            clauses.append(lits)

    # Eager 4-fibre cap <= 2 on all N words
    for F in FOUR_SETS:
        by_z = {}
        for wi, (_, w) in enumerate(sym):
            by_z.setdefault(tuple(w[i] is None for i in F), []).append(wi)
        for zmask, wis in by_z.items():
            if len(wis) < 3:
                continue
            nz_sites = [F[k] for k in range(4) if not zmask[k]]
            for a, b, c in combinations(wis, 3):
                wa, wb, wc = sym[a][1], sym[b][1], sym[c][1]
                lits = []
                ok = True
                for i in nz_sites:
                    m1 = wm(wa, wb, i)
                    m2 = wm(wa, wc, i)
                    if m1 is False or m2 is False:
                        ok = False
                        break
                    if m1 is not True:
                        lits.append(-m1)
                    if m2 is not True:
                        lits.append(-m2)
                if not ok:
                    continue
                for u, v in ((a, b), (a, c), (b, c)):
                    sw = get_sw8(u, v)
                    if sw is not False:
                        lits.append(sw)
                clauses.append(lits)

    if eager_all_wt4:
        supp_to_le4 = {tuple(i for i in range(8) if sym[wi][1][i] is not None): wi for wi in range(39)}
        for U, Uc in ALL_CUTS:
            Us = set(U)
            by_zU, by_zUc = {}, {}
            for wi in range(N):
                w = sym[wi][1]
                by_zU.setdefault(tuple(w[i] is None for i in U), []).append(wi)
                by_zUc.setdefault(tuple(w[i] is None for i in Uc), []).append(wi)
            for i1 in range(N):
                w1 = sym[i1][1]
                for i2 in by_zU[tuple(w1[i] is None for i in U)]:
                    if i2 == i1:
                        continue
                    w2 = sym[i2][1]
                    for i3 in by_zUc[tuple(w1[i] is None for i in Uc)]:
                        if i3 == i1 or i3 == i2:
                            continue
                        w3 = sym[i3][1]
                        w4 = tuple(w3[j] if j in Us else w2[j] for j in range(8))
                        supp4 = tuple(j for j in range(8) if w4[j] is not None)
                        if len(supp4) > 4:
                            continue
                        ant = []
                        ok = True
                        for j in U:
                            m = wm(w1, w2, j)
                            if m is False:
                                ok = False
                                break
                            if m is not True:
                                ant.append(-m)
                        if not ok:
                            continue
                        for j in Uc:
                            m = wm(w1, w3, j)
                            if m is False:
                                ok = False
                                break
                            if m is not True:
                                ant.append(-m)
                        if not ok:
                            continue
                        guard = []
                        for u, v in ((i1, i2), (i1, i3), (i2, i3)):
                            sw = get_sw8(u, v)
                            if sw is not False:
                                guard.append(sw)
                        if supp4 not in supp_to_le4:
                            clauses.append(ant + guard)
                        else:
                            w4_t = sym[supp_to_le4[supp4]][1]
                            for j in supp4:
                                mj = wm(w4, w4_t, j)
                                if mj is not True:
                                    clauses.append(ant + guard + ([mj] if mj is not False else []))

    return nxt - 1, clauses, words_meta, sym, x, wm


def construct_E1():
    nv, clauses, words_meta, sym, x, wm = build_84_K_sat(0, add_sym=False, eager_all_wt4=False)
    print(f"  [E1] K=0 (70w) base SAT: {nv} vars, {len(clauses)} clauses")
    t0 = time.time()
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        for rnd in range(1, 300):
            assert s.solve()
            mset = set(l for l in s.get_model() if l > 0)
            bval = [tuple(next(sv for sv in (1, 2, 3) if x[(wi, i, sv)] in mset) if i in supp else 0 for i in range(8))
                    for wi, (_, supp) in enumerate(words_meta)]
            phys = [tuple(0 if w[i] is None else bval[w[i]][i] for i in range(8)) for _, w in sym]
            w_to_i = {w: i for i, w in enumerate(phys)}
            open_cls = []
            for U, Uc in ALL_CUTS:
                Us = set(U)
                rows, cols = {}, {}
                for i, w in enumerate(phys):
                    rows.setdefault(tuple(w[j] for j in U), []).append(i)
                    cols.setdefault(tuple(w[j] for j in Uc), []).append(i)
                for i1, w1 in enumerate(phys):
                    r = tuple(w1[j] for j in U)
                    c = tuple(w1[j] for j in Uc)
                    if len(rows[r]) == 2 and len(cols[c]) == 2:
                        i2 = rows[r][0] if rows[r][1] == i1 else rows[r][1]
                        i3 = cols[c][0] if cols[c][1] == i1 else cols[c][1]
                        w4 = tuple(phys[i3][j] if j in Us else phys[i2][j] for j in range(8))
                        if w4 not in w_to_i:
                            w1s, w2s, w3s = sym[i1][1], sym[i2][1], sym[i3][1]
                            cl = [-wm(w1s, w2s, j) for j in U if wm(w1s, w2s, j) is not True] + [
                                -wm(w1s, w3s, j) for j in Uc if wm(w1s, w3s, j) is not True
                            ]
                            open_cls.append(list(set(cl)))
            if not open_cls:
                print(f"  [E1] Constructed self-closed 70w star at round {rnd} in {time.time()-t0:.2f}s")
                return ["".join(map(str, w)) for w in sorted(set(phys))]
            for cl in open_cls:
                s.add_clause(cl)
    raise AssertionError("E1 construction failed")


def construct_EK(K, label, eager_all_wt4):
    nv, clauses, words_meta, sym, x, wm = build_84_K_sat(K, add_sym=True, eager_all_wt4=eager_all_wt4)
    print(f"  [{label}] K={K} ({70+6*K}w) SAT: {nv} vars, {len(clauses)} clauses (eager_all_wt4={eager_all_wt4})")
    t0 = time.time()
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        for rnd in range(1, 15):
            assert s.solve()
            mset = set(l for l in s.get_model() if l > 0)
            bval = [tuple(next(sv for sv in (1, 2, 3) if x[(wi, i, sv)] in mset) if i in supp else 0 for i in range(8))
                    for wi, (_, supp) in enumerate(words_meta)]
            phys_all = [tuple(0 if w[i] is None else bval[w[i]][i] for i in range(8)) for _, w in sym]
            uniq_idx = {}
            for idx, pw in enumerate(phys_all):
                if pw not in uniq_idx:
                    uniq_idx[pw] = idx
            uniq = sorted(uniq_idx.keys())
            w_to_u = {w: i for i, w in enumerate(uniq)}
            blocks = set()
            for ci, (U, Uc) in enumerate(ALL_CUTS):
                Us = set(U)
                rows, cols = {}, {}
                for ui, pw in enumerate(uniq):
                    rows.setdefault(tuple(pw[j] for j in U), []).append(ui)
                    cols.setdefault(tuple(pw[j] for j in Uc), []).append(ui)
                for u1, pw1 in enumerate(uniq):
                    r = tuple(pw1[j] for j in U)
                    c = tuple(pw1[j] for j in Uc)
                    if len(rows[r]) == 2 and len(cols[c]) == 2:
                        u2 = rows[r][0] if rows[r][1] == u1 else rows[r][1]
                        u3 = cols[c][0] if cols[c][1] == u1 else cols[c][1]
                        w4 = tuple(uniq[u3][j] if j in Us else uniq[u2][j] for j in range(8))
                        if w4 in w_to_u:
                            u4 = w_to_u[w4]
                            if u1 == min(u1, u2, u3, u4):
                                blocks.add((ci, u1, u2, u3, u4))
            b_sorted = sorted(blocks)
            rows_mat = [{a: 1, d: 1, b: -1, c: -1} for (_, a, b, c, d) in b_sorted]
            verdict, cert = core.decide_phases(rows_mat, len(uniq))
            if verdict == "SOLVABLE":
                print(f"  [{label}] Constructed {len(uniq)}w phase-solvable extension at round {rnd} in {time.time()-t0:.2f}s")
                return ["".join(map(str, w)) for w in uniq]
            cl = []
            for r_i in cert:
                ci, a, b, c, d = b_sorted[r_i]
                U, Uc = ALL_CUTS[ci]
                sa, sb, sc, sd = [sym[uniq_idx[uniq[u]]][1] for u in (a, b, c, d)]
                for j in U:
                    for m in (wm(sa, sb, j), wm(sc, sd, j)):
                        if m is not True:
                            cl.append(-m)
                for j in Uc:
                    for m in (wm(sa, sc, j), wm(sb, sd, j)):
                        if m is not True:
                            cl.append(-m)
            s.add_clause(list(set(cl)))
    raise AssertionError(f"{label} construction failed")


def independent_audit_extension(word_strs, K_expected, label, expect_closed=False, expect_zero_le4=False):
    """Stand-alone exact audit from literal word list only (no SAT assumptions)."""
    W = [tuple(int(c) for c in s) for s in word_strs]
    n = len(W)
    assert len(set(W)) == n and (0,) * 8 in W
    w_idx = {w: i for i, w in enumerate(W)}

    # 1. Distance >= 3 (H_d3)
    dists = Counter(sum(a != b for a, b in zip(u, v)) for u, v in combinations(W, 2))
    assert min(dists) >= 3

    # 2. 4-fibre cap <= 2 on all 70 four-sets
    for F in FOUR_SETS:
        assert max(Counter(tuple(w[j] for j in F) for w in W).values()) <= 2

    # 3. Exact 35-cut star at 0^8 and collision tests from avoidance_residual.md
    z = (0,) * 8
    twins_0 = [w for w in W if sum(v != 0 for v in w) == 3]
    w4_0 = [w for w in W if sum(v != 0 for v in w) == 4]
    assert len(twins_0) == 8 and len(w4_0) == 30
    assert {tuple(j for j in range(8) if w[j] != 0) for w in twins_0} == set(DS_84)
    assert {tuple(j for j in range(8) if w[j] != 0) for w in w4_0} == LONG_SET_84

    opp_by_dist = Counter()
    opps_seen = Counter()
    used_d8 = set()
    for U, Uc in ALL_CUTS:
        Us = set(U)
        pU = [w for w in W if w != z and all(w[j] == 0 for j in Uc)]
        pUc = [w for w in W if w != z and all(w[j] == 0 for j in U)]
        assert len(pU) == 1 and len(pUc) == 1
        opp = tuple(pU[0][j] if j in Us else pUc[0][j] for j in range(8))
        assert opp in w_idx
        opps_seen[opp] += 1
        d_opp = sum(v != 0 for v in opp)
        if opps_seen[opp] == 1:
            opp_by_dist[d_opp] += 1
        if d_opp == 8:
            used_d8.add(opp)
    assert opp_by_dist == {6: 4, 7: 24, 8: 3}
    # Collision tests: every dist-6 opposite has multiplicity 2; every dist-7 and dist-8 opposite has multiplicity 1
    for opp, mult in opps_seen.items():
        d_opp = sum(v != 0 for v in opp)
        assert mult == (2 if d_opp == 6 else 1)

    # 4. Internal blocks, open rectangles, and exact rational phase solution
    blocks = []
    open_r = 0
    open_le4 = 0
    for ci, (U, Uc) in enumerate(ALL_CUTS):
        Us = set(U)
        rows, cols = {}, {}
        for i, w in enumerate(W):
            rows.setdefault(tuple(w[j] for j in U), []).append(i)
            cols.setdefault(tuple(w[j] for j in Uc), []).append(i)
        for i1, w1 in enumerate(W):
            r = tuple(w1[j] for j in U)
            c = tuple(w1[j] for j in Uc)
            if len(rows[r]) == 2 and len(cols[c]) == 2:
                i2 = rows[r][0] if rows[r][1] == i1 else rows[r][1]
                i3 = cols[c][0] if cols[c][1] == i1 else cols[c][1]
                w4 = tuple(W[i3][j] if j in Us else W[i2][j] for j in range(8))
                if w4 in w_idx:
                    i4 = w_idx[w4]
                    if i1 == min(i1, i2, i3, i4):
                        blocks.append((ci, i1, i4, i2, i3))
                else:
                    open_r += 1
                    if sum(v != 0 for v in w4) <= 4:
                        open_le4 += 1
    if expect_closed:
        assert open_r == 0
    if expect_zero_le4:
        assert open_le4 == 0

    rows_mat = [{a: 1, d: 1, b: -1, c: -1} for (_, a, d, b, c) in blocks]
    verdict, phi = core.decide_phases(rows_mat, n)
    assert verdict == "SOLVABLE"
    ok_phi, bad = core.verify_phase_solution(rows_mat, phi)
    assert ok_phi

    # 5. Complete connected bipartite Latin twin classes check
    twin_by_D = {tuple(j for j in range(8) if w[j] != 0): w for w in twins_0}
    complete_twins = 0
    for d in DS_84:
        dc = tuple(i for i in range(8) if i not in d)
        qk = tuple(twin_by_D[d][i] for i in d)
        U0 = [tuple(w[e] for e in dc) for w in W if all(w[i] == 0 for i in d)]
        Uq = [tuple(w[e] for e in dc) for w in W if tuple(w[i] for i in d) == qk]
        if len(U0) == 8 and set(U0) == set(Uq):
            # Verify bipartite 4+4 Latin and connected
            adj = {u: set() for u in U0}
            for e_idx in range(5):
                buck = {}
                for u in U0:
                    buck.setdefault(u[e_idx], []).append(u)
                assert len(buck) == 4 and all(len(v) == 2 for v in buck.values())
                for u, v in buck.values():
                    adj[u].add(v)
                    adj[v].add(u)
            col = {U0[0]: 0}
            q = [U0[0]]
            while q:
                u = q.pop()
                for v in adj[u]:
                    if v not in col:
                        col[v] = 1 - col[u]
                        q.append(v)
                    else:
                        assert col[v] != col[u]
            assert len(col) == 8
            complete_twins += 1
    assert complete_twins >= K_expected

    # 6. Exact unused full-distance symbol bounds at 0^8: cur(i,b) <= 2 + 4*a3(i,b) + F_0(i,b)
    unused_d8 = [w for w in W if all(v != 0 for v in w) and w not in used_d8]
    w4_by_T = {tuple(j for j in range(8) if w[j] != 0): w for w in w4_0}
    for i in range(8):
        tot_ub = 0
        for b in (1, 2, 3):
            a3_ib = sum(1 for w in twins_0 if w[i] == b)
            F_ib = sum(1 for T, w in w4_by_T.items() if T not in LONG_CUT_SIDES_84 and w[i] == b)
            ub = 2 + 4 * a3_ib + F_ib
            tot_ub += ub
            cur = sum(1 for w in unused_d8 if w[i] == b)
            assert cur <= ub, (label, i, b, cur, ub)
        assert tot_ub == 30

    print(f"  [AUDIT {label}] PASS: {n} words, min_d={min(dists)}, cap<=2, blocks={len(blocks)} (EXACT RATIONAL PHASE SOLUTION), "
          f"open_r={open_r} (le4={open_le4}), complete_twin_classes={complete_twins}/8, unused_d8={len(unused_d8)}/30, all 24 symbol bounds OK.")


def exhaustive_nonextendability_E1(word_strs):
    """Exhaustively check all 3^5=243 weight-5 contexts for each of the 8 twin classes of E1."""
    W = [tuple(int(c) for c in s) for s in word_strs]
    wset = set(W)
    twins_0 = {tuple(j for j in range(8) if w[j] != 0): w for w in W if sum(v != 0 for v in w) == 3}
    w4_0 = {tuple(j for j in range(8) if w[j] != 0): w for w in W if sum(v != 0 for v in w) == 4}
    fib = {F: Counter(tuple(w[j] for j in F) for w in W) for F in FOUR_SETS}

    print("=== Exhaustive Twin-Class Extension Test on E1 (70w self-closed) ===")
    zero_classes = []
    for k, d in enumerate(DS_84):
        dc = tuple(i for i in range(8) if i not in d)
        dp = DISJ_84[d]
        qk = tuple(twins_0[d][i] for i in d)
        b_phys = [twins_0[dp]] + [w4_0[tuple(i for i in dc if i != e)] for e in dp]
        cands = []
        for a in product((1, 2, 3), repeat=5):
            if any(sum(a[idx] == b[dc[idx]] for idx in range(5)) > 2 for b in b_phys):
                continue
            w5 = [0] * 8
            w8 = [0] * 8
            for idx, e in enumerate(dc):
                w5[e] = a[idx]
                w8[e] = a[idx]
            for idx, e in enumerate(d):
                w8[e] = qk[idx]
            w5, w8 = tuple(w5), tuple(w8)
            if any(0 < sum(u != v for u, v in zip(w5, w)) < 3 for w in W):
                continue
            if any(0 < sum(u != v for u, v in zip(w8, w)) < 3 for w in W):
                continue
            if any(fib[F][tuple(w5[j] for j in F)] >= 2 for F in FOUR_SETS):
                continue
            if w8 not in wset and any(fib[F][tuple(w8[j] for j in F)] >= 2 for F in FOUR_SETS):
                continue
            if any(j2 != k and tuple(w5[i] for i in d2) == tuple(twins_0[d2][i] for i in d2)
                   for j2, d2 in enumerate(DS_84)):
                continue
            cands.append(a)
        by0 = {1: [], 2: [], 3: []}
        for a in cands:
            by0[a[0]].append(a)
        triples = 0
        for a1 in by0[1]:
            for a2 in by0[2]:
                if any(a1[i] == a2[i] for i in range(5)):
                    continue
                a3 = tuple(6 - a1[i] - a2[i] for i in range(5))
                if a3 not in by0[3]:
                    continue
                A4 = [(0, 0, 0, 0, 0), a1, a2, a3]
                B4 = [tuple(b[e] for e in dc) for b in b_phys]
                adj = {i: set() for i in range(8)}
                for i in range(4):
                    for j in range(4):
                        if any(A4[i][m] == B4[j][m] for m in range(5)):
                            adj[i].add(4 + j)
                            adj[4 + j].add(i)
                seen = {0}
                q = [0]
                while q:
                    u = q.pop()
                    for v in adj[u]:
                        if v not in seen:
                            seen.add(v)
                            q.append(v)
                if len(seen) == 8:
                    triples += 1
        print(f"  D_{k}={d}: {len(cands):2d} valid single contexts -> {triples} valid connected Latin A_k triples")
        if triples == 0:
            zero_classes.append(k)
    assert len(zero_classes) > 0
    print(f"  => E1 has 0 compatible connected Latin halves A_k for twin classes {zero_classes}: provably non-extendable to (S)+(P)!")


def main():
    measure_untwinned_and_shapes()
    print("\n=== Deterministic Construction & Independent Verification of Partial Extensions ===")
    e1 = construct_E1()
    e2 = construct_EK(4, "E2", eager_all_wt4=True)
    e3 = construct_EK(6, "E3", eager_all_wt4=False)

    out_json = Path(__file__).with_name("witnesses_partial.json")
    out_json.write_text(json.dumps({"E1_70w_self_closed": e1, "E2_94w_K4_zero_le4": e2, "E3_106w_K6": e3}, indent=2),
                        encoding="utf-8")
    print(f"  Saved literal partial witnesses to {out_json.name}")

    saved = json.loads(out_json.read_text(encoding="utf-8"))
    independent_audit_extension(saved["E1_70w_self_closed"], 0, "E1 (70w self-closed)", expect_closed=True, expect_zero_le4=True)
    independent_audit_extension(saved["E2_94w_K4_zero_le4"], 4, "E2 (94w K=4)", expect_closed=False, expect_zero_le4=True)
    independent_audit_extension(saved["E3_106w_K6"], 6, "E3 (106w K=6)", expect_closed=False, expect_zero_le4=False)
    exhaustive_nonextendability_E1(saved["E1_70w_self_closed"])
    print("ALL EXTENSION CHECKS PASSED")


if __name__ == "__main__":
    main()

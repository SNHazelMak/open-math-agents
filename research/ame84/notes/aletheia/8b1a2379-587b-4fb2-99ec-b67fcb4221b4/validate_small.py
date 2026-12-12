"""Small-case validation of ame512_sat (support encoding) and ame512_core (exact phase stage).

1. (4,2): all C(16,8) subsets checked by core.check_support  vs  SAT model enumeration (no normalisation).
2. (6,2): independent block generator for cut S0={0,1,2}: (row perfect matching) x (column perfect
   matching) x (bijection of pairs), filtered by core.check_support  vs  SAT enumeration.
3. Every support is phase-decided exactly; every verdict is re-checked from its certificate
   (dyadic/rational solution: integrality of each equation; infeasible: y^T A = 0 and odd sum).
4. Twin-context graphs (partners at distance m-1) are tested for bipartiteness (Lemma 3 of draft_1):
   every phase-feasible support must give bipartite graphs.
Run: python validate_small.py   (deterministic, ~1-2 min)
"""
import sys
import time
from itertools import combinations, permutations

import ame512_core as core
import ame512_sat as sat


def perfect_matchings(pts):
    if not pts:
        yield []
        return
    a = pts[0]
    for i in range(1, len(pts)):
        b = pts[i]
        rest = pts[1:i] + pts[i + 1:]
        for mm in perfect_matchings(rest):
            yield [(a, b)] + mm


def block_generator(n, d):
    m = n // 2
    S = list(range(m))
    Sc = list(range(m, n))
    L = d ** m
    out = set()
    rowsM = list(perfect_matchings(list(range(L))))
    colsM = list(perfect_matchings(list(range(L))))
    for rm in rowsM:
        for cm in colsM:
            for perm in permutations(range(L // 2)):
                C = []
                for i, (a, a2) in enumerate(rm):
                    c, c2 = cm[perm[i]]
                    for r in (a, a2):
                        for cc in (c, c2):
                            C.append(r + cc * d ** m)  # sites 0..m-1 low digits = row pattern
                ok, _, _ = core.check_support(C, n, d, want_blocks=False)
                if ok:
                    out.add(tuple(sorted(C)))
    return out


def twin_graphs(C, n, d):
    """For every twin profile (D, p, q) (partners at distance m-1) return (n_shared_contexts, bipartite?)."""
    m = n // 2
    Cs = set(C)
    sig = core.partner_maps(C, n, d)
    res = {}
    for T, s in sig.items():
        for x, y in s.items():
            D = core.diffset(x, y, n, d)
            if len(D) != m - 1 or x > y:
                continue
            E = [i for i in range(n) if i not in D]
            dx, dy = core.digits(x, n, d), core.digits(y, n, d)
            p, q = tuple(dx[i] for i in D), tuple(dy[i] for i in D)
            key = (D, min(p, q), max(p, q))
            if key in res:
                continue
            P = min(p, q)
            Q = max(p, q)
            # contexts of P and of Q
            ctxP, ctxQ = {}, {}
            for w in Cs:
                dw = core.digits(w, n, d)
                pd = tuple(dw[i] for i in D)
                ctx = tuple(dw[i] for i in E)
                if pd == P:
                    ctxP[ctx] = w
                elif pd == Q:
                    ctxQ[ctx] = w
            shared = sorted(set(ctxP) & set(ctxQ))
            # graph on shared contexts: u ~ u' if u' is the other P-context with the same value at e
            adj = {u: set() for u in shared}
            bad_closure = False
            for u in shared:
                for k in range(len(E)):
                    others = [v for v in ctxP if v != u and v[k] == u[k]]
                    assert len(others) == 1
                    v = others[0]
                    if v not in adj:
                        bad_closure = True
                    else:
                        adj[u].add(v)
            col = {}
            bip = True
            for u in shared:
                if u in col:
                    continue
                col[u] = 0
                stack = [u]
                while stack:
                    a = stack.pop()
                    for b in adj[a]:
                        if b not in col:
                            col[b] = 1 - col[a]
                            stack.append(b)
                        elif col[b] == col[a]:
                            bip = False
            res[key] = (len(shared), bip, bad_closure)
    return res


def phase_all(supports, n, d, label):
    feas = infeas = 0
    twin_stats = {"feasible": {}, "infeasible": {}}
    for C in supports:
        ok, why, blocks = core.check_support(C, n, d)
        assert ok, why
        rows, N, _ = core.phase_matrix(C, blocks)
        st, res = core.decide_phases(rows, N)
        if st == "SOLVABLE":
            assert core.verify_phase_solution(rows, res)[0]
            psi = core.build_state(C, res, n, d)
            assert core.numeric_max_cut_error(psi, n, d) < 1e-9   # float sanity only
            feas += 1
            bucket = "feasible"
        else:
            assert core.verify_infeasibility_certificate(rows, N, res)
            infeas += 1
            bucket = "infeasible"
        tg = twin_graphs(C, n, d)
        for key, (sz, bip, badc) in tg.items():
            assert not badc, "twin propagation closure failed"
            k = (sz, bip)
            twin_stats[bucket][k] = twin_stats[bucket].get(k, 0) + 1
        if bucket == "feasible":
            assert all(b for (_, b, _) in tg.values()), "Lemma 3 violated"
    print("[%s] supports=%d phase-feasible=%d phase-infeasible=%d" % (label, len(supports), feas, infeas))
    print("   twin classes (shared contexts, bipartite) -> count:", twin_stats)
    return feas, infeas


def main():
    t0 = time.time()
    # (4,2) brute force
    n, d = 4, 2
    brute = set()
    for C in combinations(range(d ** n), 2 * d ** (n // 2)):
        if core.check_support(C, n, d, want_blocks=False)[0]:
            brute.add(tuple(C))
    satset = set(sat.enumerate_supports(n, d, normalize=False))
    print("(4,2): brute-force supports", len(brute), " SAT supports", len(satset), " equal:", brute == satset)
    assert brute == satset
    satn = set(sat.enumerate_supports(n, d, normalize=True))
    assert satn == {C for C in brute if 0 in C}
    f, i = phase_all(sorted(brute), n, d, "(4,2)")
    assert f == 0  # AME(4,2) does not exist (Higuchi-Sudbery), consistency check
    # (6,2) independent block generator
    n, d = 6, 2
    gen = block_generator(n, d)
    satset = set(sat.enumerate_supports(n, d, normalize=False))
    print("(6,2): block-generator supports", len(gen), " SAT supports", len(satset), " equal:", gen == satset)
    assert gen == satset
    satn = set(sat.enumerate_supports(n, d, normalize=True))
    assert satn == {C for C in gen if 0 in C}
    phase_all(sorted(gen), n, d, "(6,2)")
    # (8,2): support level must be UNSAT (OA(32,8,2,4) violates the Rao bound 1+8+28=37>32)
    st, _, _ = sat.cegar(8, 2, normalize=True, log=lambda *a: None)
    print("(8,2): support-level result:", st)
    assert st == "UNSAT"
    print("ALL CHECKS PASSED (%.1fs)" % (time.time() - t0))


if __name__ == "__main__":
    main()

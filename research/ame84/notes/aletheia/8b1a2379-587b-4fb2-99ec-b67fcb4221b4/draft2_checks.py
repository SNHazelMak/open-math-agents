"""Checks for draft_2.md (deterministic; no (8,4) CNF is built or solved).

1. Lazy-rectangle encoding (ame512_lazy) vs eager encoding (ame512_sat) and brute force:
   identical support sets on (4,2) and (6,2); built base sizes equal the predicted counts;
   (4,2) phase CEGAR and (8,2) support stage end UNSAT (uncertified solver returns, consistency only).
2. Lemma 3(2') in the analogues (2m, d): for every (m-1)-set D, pattern p and component K of the
   context multigraph G_p, at most one mate pattern q occupies K, and the occupied set of each mate is
   a union of components.  Patterns with two or more mates are tallied by phase verdict.
3. The (4,2) parity supports: an independent recomputation of the three rectangle equations whose
   signed sum cancels with odd total (no ame512_core block machinery).
4. (8,4) base size of the lazy encoding (counts only).
"""
import sys
import time
from collections import Counter
from itertools import combinations, product

import ame512_core as core
import ame512_lazy as lazy
import ame512_sat as sat


def components(vertices, edges):
    parent = {v: v for v in vertices}

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    for a, b in edges:
        parent[find(a)] = find(b)
    comp = {}
    for v in vertices:
        comp.setdefault(find(v), set()).add(v)
    return list(comp.values())


def mate_structure(C, n, d):
    """Return Counter of (number of mates of p) over all (D, p) with |D| = m-1, after asserting
    Lemma 3(1) and 3(2') (at most one mate per component of G_p)."""
    m = n // 2
    Dg = {w: core.digits(w, n, d) for w in C}
    tally = Counter()
    for Dset in combinations(range(n), m - 1):
        E = tuple(i for i in range(n) if i not in Dset)
        by_p = {}
        for w in C:
            by_p.setdefault(core.pattern(Dg[w], Dset), set()).add(core.pattern(Dg[w], E))
        for p, U in by_p.items():
            assert len(U) == 2 * d
            edges = []
            for k in range(len(E)):
                byk = {}
                for u in U:
                    byk.setdefault(u[k], []).append(u)
                assert all(len(v) == 2 for v in byk.values())
                edges += [tuple(v) for v in byk.values()]
            comps = components(U, edges)
            mates = {}
            for q, V in by_p.items():
                if q != p and all(a != b for a, b in zip(p, q)):
                    shared = U & V
                    if shared:
                        mates[q] = shared
            for q, sh in mates.items():   # Lemma 3(1): shared set is a union of components
                assert all(K <= sh or not (K & sh) for K in comps)
            for K in comps:               # Lemma 3(2'): at most one mate per component
                assert sum(1 for sh in mates.values() if K <= sh) <= 1
            tally[len(mates)] += 1
    return tally


def phase_verdict(C, n, d):
    ok, _, blocks = core.check_support(C, n, d)
    assert ok
    rows, N, _ = core.phase_matrix(C, blocks)
    st, res = core.decide_phases(rows, N)
    if st == "SOLVABLE":
        assert core.verify_phase_solution(rows, res)[0]
    else:
        assert core.verify_infeasibility_certificate(rows, N, res)
    return st


def check_lazy():
    for (n, d) in [(4, 2), (6, 2)]:
        t = time.time()
        eager = set(sat.enumerate_supports(n, d, normalize=False))
        lz, st = lazy.enumerate_supports(n, d, normalize=False)
        assert len(lz) == len(set(lz))
        print("(%d,%d) eager %d lazy %d equal %s  lazy stats %s (%.1fs)"
              % (n, d, len(eager), len(lz), eager == set(lz), st, time.time() - t))
        assert eager == set(lz)
    brute = [C for C in combinations(range(16), 8) if core.check_support(C, 4, 2, want_blocks=False)[0]]
    assert set(brute) == set(lazy.enumerate_supports(4, 2)[0])
    print("(4,2) lazy == brute force over C(16,8):", len(brute))
    for (n, d, dm, norm) in [(4, 2, 1, True), (6, 2, 1, False), (4, 4, 2, True), (6, 4, 2, True)]:
        cl, top = lazy.base_clauses(n, d, dmin=dm, normalize=norm)
        pr = lazy.predicted_base_size(n, d, dmin=dm, normalize=norm)
        assert (top, len(cl)) == (pr["vars"], pr["clauses"])
        print("base size built == predicted", (n, d, dm, norm), top, len(cl))
    st, _, stats = lazy.cegar(4, 2, log=lambda *_: None)
    print("(4,2) lazy phase CEGAR:", st, {k: v for k, v in stats.items() if k != "cut_lengths"})
    assert st == "UNSAT"
    L = lazy.LazySupportSolver(8, 2)
    r = L.next_support()
    print("(8,2) lazy support stage:", "UNSAT" if r is None else "found", L.stats)
    assert r is None


def check_mates(limit44=3000, limit64=10):
    for (n, d, lim, dm) in [(4, 2, None, 1), (6, 2, None, 1), (4, 4, limit44, 1), (6, 4, limit64, 2)]:
        t = time.time()
        if lim is None:
            sols = sat.enumerate_supports(n, d, normalize=False)
        elif n == 4:
            sols, _ = lazy.enumerate_supports(n, d, normalize=True, dmin=dm, limit=lim)
        else:   # the lazy base instance is slow on (6,4); see draft_2 section 4.2
            sols = sat.enumerate_supports(n, d, normalize=True, dmin=dm, limit=lim)
        tally = Counter()
        for C in sols:
            v = phase_verdict(C, n, d)
            for k, c in mate_structure(C, n, d).items():
                tally[(v, k)] += c
        print("(%d,%d)%s %d supports; (phase verdict, #mates of p) -> #(D,p): %s (%.1fs)"
              % (n, d, "" if lim is None else " sample dmin>=%d" % dm, len(sols),
                 dict(sorted(tally.items())), time.time() - t))


def check_parity_independently():
    bits = lambda x: tuple(x >> i & 1 for i in range(4))
    for parity in (0, 1):
        C = {x for x in range(16) if bin(x).count("1") % 2 == parity}
        eqs = []
        seen = set()
        for S in [(0, 1), (0, 2), (0, 3)]:
            Sc = tuple(i for i in range(4) if i not in S)
            for x in sorted(C):
                for w in sorted(C):
                    bx, bw = bits(x), bits(w)
                    if x < w and all(bx[i] != bw[i] for i in range(4)):
                        # block {x, w} + its two other corners (S-part of x with S^c-part of w, etc.)
                        y = sum((bx[i] if i in S else bw[i]) << i for i in range(4))
                        z = sum((bw[i] if i in S else bx[i]) << i for i in range(4))
                        if y in C and z in C and frozenset((x, w, y, z)) not in seen:
                            seen.add(frozenset((x, w, y, z)))
                            # equation: phi(x) + phi(w) - phi(y) - phi(z) = 1/2 (any orientation is
                            # this up to sign; a sign change does not change 1/2 mod 1)
                            eqs.append({x: 1, w: 1, y: -1, z: -1})
        # an odd +-1 combination that cancels gives 0 = (odd)/2 mod 1, a contradiction
        found = None
        for k in (1, 3):
            for idx in combinations(range(len(eqs)), k):
                for sg in product((1, -1), repeat=k):
                    tot = Counter()
                    for i, s in zip(idx, sg):
                        for w, c in eqs[i].items():
                            tot[w] += s * c
                    if not any(tot.values()):
                        found = [(eqs[i], s) for i, s in zip(idx, sg)]
                        break
                if found:
                    break
            if found:
                break
        assert found and len(found) % 2 == 1
        print("parity %d: %d rectangle equations; cancelling odd combination of %d: %s"
              % (parity, len(eqs), len(found), found))


def size_84():
    print("(8,4) lazy base instance (counts only):", lazy.predicted_base_size(8, 4))
    print("(8,4) lazy base instance + (H_d3) clauses:", lazy.predicted_base_size(8, 4, dmin=3))


if __name__ == "__main__":
    t0 = time.time()
    check_lazy()
    check_parity_independently()
    check_mates()
    size_84()
    print("ALL CHECKS PASSED (%.1fs)" % (time.time() - t0))

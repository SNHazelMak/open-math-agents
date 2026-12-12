"""Exhaustive check of the combinatorial core of Lemma 3 (twin classes) for (8,4).

Context sets of one D-pattern p (|D| = 3) are 8 words in Z_4^5 in which every symbol occurs exactly
twice in every coordinate.  Up to relabelling symbols, coordinate e is a perfect matching M_e of the
8 contexts (pairs with equal symbol at e).  Hypothesis H_d3 (no support words at distance 1 or 2)
means two distinct contexts agree in <= 2 coordinates, i.e. every pair has multiplicity <= 2 in the
multiset {M_1..M_5}.  Conversely every such multiset is realised (label the pairs of each M_e by
0..3); contexts are distinct because no pair has multiplicity 5.

The twin graph is the union of the five matchings restricted to the shared contexts, which is a union
of components of G = M_1 + ... + M_5 (twin propagation).  Checked here, over ALL multisets:
  (a) every component of G has 4 or 8 vertices;
  (b) no component with 4 vertices is bipartite (the hand proof: agreement counts would sum to 5
      over two pairs, each <= 2);
  (c) a bipartite component with 8 vertices has parts of size 4 with no internal agreement
      (each part is a Latin set: 4 contexts pairwise at distance 5).
Also counted: multisets (up to the S_8 relabelling of contexts that fixes M_1, and order of M_2..M_5)
by component structure.  WLOG M_1 = {01,23,45,67} (S_8 is transitive on perfect matchings).
Run: python twin_lemma_check.py   (deterministic, pure Python)
"""
import sys
import time
from itertools import combinations


def perfect_matchings(pts):
    if not pts:
        yield ()
        return
    a = pts[0]
    for i in range(1, len(pts)):
        rest = pts[1:i] + pts[i + 1:]
        for mm in perfect_matchings(rest):
            yield ((a, pts[i]),) + mm


def main():
    t0 = time.time()
    PM = list(perfect_matchings(list(range(8))))
    assert len(PM) == 105
    M1 = ((0, 1), (2, 3), (4, 5), (6, 7))
    i1 = PM.index(M1)
    pid = {}
    for a, b in combinations(range(8), 2):
        pid[(a, b)] = len(pid)
    PMp = [[pid[e] for e in M] for M in PM]
    stats = {}
    total = 0
    mult = [0] * 28
    for e in PMp[i1]:
        mult[e] += 1

    def rec(start, depth, chosen):
        nonlocal total
        if depth == 4:
            total += 1
            classify(chosen)
            return
        for j in range(start, 105):
            ok = True
            for e in PMp[j]:
                if mult[e] >= 2:
                    ok = False
                    break
            if not ok:
                continue
            for e in PMp[j]:
                mult[e] += 1
            chosen.append(j)
            rec(j, depth + 1, chosen)
            chosen.pop()
            for e in PMp[j]:
                mult[e] -= 1

    def classify(chosen):
        Ms = [PM[i1]] + [PM[j] for j in chosen]
        adj = [set() for _ in range(8)]
        for M in Ms:
            for a, b in M:
                adj[a].add(b)
                adj[b].add(a)
        seen = [False] * 8
        sig = []
        for s in range(8):
            if seen[s]:
                continue
            comp, col, bip = [s], {s: 0}, True
            seen[s] = True
            k = 0
            while k < len(comp):
                a = comp[k]
                k += 1
                for b in adj[a]:
                    if b not in col:
                        col[b] = 1 - col[a]
                        seen[b] = True
                        comp.append(b)
                    elif col[b] == col[a]:
                        bip = False
            size = len(comp)
            assert size in (4, 8), "(a) fails"
            if size == 4:
                assert not bip, "(b) fails"
            if size == 8 and bip:
                parts = [[v for v in comp if col[v] == c] for c in (0, 1)]
                assert len(parts[0]) == len(parts[1]) == 4, "(c) fails"
                for M in Ms:
                    for a, b in M:
                        assert col[a] != col[b], "(c) fails: internal agreement"
            sig.append((size, bip))
        key = tuple(sorted(sig))
        stats[key] = stats.get(key, 0) + 1

    rec(0, 0, [])
    print("multisets {M1 fixed, M2<=...<=M5} with pair multiplicity <= 2:", total)
    for k, v in sorted(stats.items()):
        print("   components (size, bipartite):", k, "->", v)
    print("(a) sizes in {4,8}, (b) no bipartite 4-component, (c) bipartite 8-components are 4+4 Latin: verified")
    print("ALL CHECKS PASSED (%.1fs)" % (time.time() - t0))


if __name__ == "__main__":
    main()

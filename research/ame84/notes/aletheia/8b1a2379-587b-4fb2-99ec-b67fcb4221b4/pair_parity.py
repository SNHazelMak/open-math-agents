"""Lemma 5 of draft_2 (pair-transport parity), checked exactly on the small analogues.

For a support C satisfying (S), every K22 block (x, y, z, w) (y row partner, z column partner,
w fourth corner) gives  phi(x) + phi(w) - phi(y) - phi(z) = 1/2 (mod 1), which can be read as
  diagonal form:  Sig{x,w} - Sig{y,z} = 1/2        Sig{a,b} = phi(a) + phi(b)
  row form:       Dif(x,y) - Dif(z,w) = 1/2        Dif(a,b) = phi(a) - phi(b)
  column form:    Dif(x,z) - Dif(y,w) = 1/2
Delta = graph on unordered diagonal pairs, one edge {x,w}-{y,z} per block.
Lambda = graph on ordered partner pairs, edges (x,y)-(z,w), (y,x)-(w,z), (x,z)-(y,w), (z,x)-(w,y).
(P) implies both graphs are bipartite (an odd cycle sums to an odd multiple of 1/2, while its
left-hand sides telescope to 0).  The converse fails in general; Prop. 2 is the exact test.

This script tallies, for each support, (phase verdict, Delta bipartite?, Lambda bipartite?) and
asserts the lemma (feasible => both bipartite).  Deterministic.
"""
import time
from collections import Counter

import ame512_core as core
import ame512_lazy as lazy
import ame512_sat as sat


def bipartite(edges):
    adj = {}
    for a, b in edges:
        if a == b:
            return False
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    col = {}
    for s in adj:
        if s in col:
            continue
        col[s] = 0
        stack = [s]
        while stack:
            v = stack.pop()
            for u in adj[v]:
                if u not in col:
                    col[u] = col[v] ^ 1
                    stack.append(u)
                elif col[u] == col[v]:
                    return False
    return True


def pair_graphs(blocks):
    delta, lam = [], []
    for (_, x, y, z, w) in blocks:
        delta.append((frozenset((x, w)), frozenset((y, z))))
        lam += [((x, y), (z, w)), ((y, x), (w, z)), ((x, z), (y, w)), ((z, x), (w, y))]
    return delta, lam


def classify(C, n, d):
    ok, _, blocks = core.check_support(C, n, d)
    assert ok
    rows, N, _ = core.phase_matrix(C, blocks)
    st, res = core.decide_phases(rows, N)
    if st == "SOLVABLE":
        assert core.verify_phase_solution(rows, res)[0]
    else:
        assert core.verify_infeasibility_certificate(rows, N, res)
    delta, lam = pair_graphs(blocks)
    key = (st, "Delta-bip" if bipartite(delta) else "Delta-ODD", "Lambda-bip" if bipartite(lam) else "Lambda-ODD")
    if st == "SOLVABLE":
        assert key[1:] == ("Delta-bip", "Lambda-bip"), "Lemma 5 violated"
    return key


def main():
    t0 = time.time()
    cases = [("(4,2) all", sat.enumerate_supports(4, 2, normalize=False), 4, 2),
             ("(6,2) all", sat.enumerate_supports(6, 2, normalize=False), 6, 2),
             ("(4,4) first 20000 with 0 in C (eager solver order; not exhaustive)",
              sat.enumerate_supports(4, 4, normalize=True, limit=20000), 4, 4)]
    for name, sols, n, d in cases:
        t = time.time()
        tally = Counter(classify(C, n, d) for C in sols)
        print(name, len(sols), "supports (%.1fs)" % (time.time() - t))
        for k, v in sorted(tally.items()):
            print("   ", k, v)
    print("Lemma 5 (feasible => Delta and Lambda bipartite) holds on all; total %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()

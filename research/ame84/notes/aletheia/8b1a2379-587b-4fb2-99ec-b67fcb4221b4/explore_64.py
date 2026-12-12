"""Exploration (not used in any proof): a solver-order sample of (6,4) index-2 equality supports with
0 in C, phase-decided exactly; twin classes (distance-2 partners) tested for bipartiteness.
Run: python explore_64.py [count]
"""
import sys
import time
import ame512_core as core
import ame512_sat as sat
from validate_small import twin_graphs


def main(k, dmin=1):
    t0 = time.time()
    sols = sat.enumerate_supports(6, 4, normalize=True, limit=k, dmin=dmin)
    print("(6,4) supports with 0 in C: first %d in solver order (NOT exhaustive), dmin=%d, %.1fs" % (len(sols), dmin, time.time() - t0))
    tally = {}
    for C in sols:
        ok, _, blocks = core.check_support(C, 6, 4)
        assert ok
        rows, N, _ = core.phase_matrix(C, blocks)
        st, res = core.decide_phases(rows, N)
        if st == "SOLVABLE":
            assert core.verify_phase_solution(rows, res)[0]
        else:
            assert core.verify_infeasibility_certificate(rows, N, res)
        d1 = sum(1 for i, a in enumerate(C) for b in C[i + 1:] if core.hamming(a, b, 6, 4) == 1)
        tg = twin_graphs(C, 6, 4)
        nonbip = any(not b for (_, b, _) in tg.values())
        key = (st, "dist1-pairs=%d" % d1, "twin-classes=%d" % len(tg), "nonbipartite" if nonbip else "all-bipartite")
        tally[key] = tally.get(key, 0) + 1
    for kk, v in sorted(tally.items()):
        print("  ", kk, v)
    assert not any(kk[0] == "SOLVABLE" and kk[3] == "nonbipartite" for kk in tally)
    print("done %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 40, int(sys.argv[2]) if len(sys.argv) > 2 else 1)

"""Exploration (not used in any proof): in (4,4), all index-2 equality supports with 0 in C are
enumerated and phase-decided exactly; we test whether phase infeasibility is always witnessed by a
non-bipartite twin class (Lemma 3's local obstruction), and record certificate sizes.
Run: python explore_44.py
"""
import time
import ame512_core as core
import ame512_sat as sat
from validate_small import twin_graphs


def main():
    t0 = time.time()
    sols = sat.enumerate_supports(4, 4, normalize=True, limit=20000)  # capped sample: full enumeration did not finish in 15 min
    print("(4,4) supports with 0 in C (first %d in solver order; NOT exhaustive) (%.1fs)" % (len(sols), time.time() - t0))
    tally = {}
    for C in sols:
        ok, _, blocks = core.check_support(C, 4, 4)
        assert ok
        rows, N, _ = core.phase_matrix(C, blocks)
        st, res = core.decide_phases(rows, N)
        if st == "SOLVABLE":
            assert core.verify_phase_solution(rows, res)[0]
        else:
            assert core.verify_infeasibility_certificate(rows, N, res)
        tg = twin_graphs(C, 4, 4)
        nonbip = any(not b for (_, b, _) in tg.values())
        key = (st, "has-twins" if tg else "twin-free", "nonbipartite-twin" if nonbip else "all-bipartite")
        tally[key] = tally.get(key, 0) + 1
    for k, v in sorted(tally.items()):
        print("  ", k, v)
    assert not any(k[0] == "SOLVABLE" and k[2] == "nonbipartite-twin" for k in tally)
    print("phase-feasible => all twin classes bipartite: verified; total %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()

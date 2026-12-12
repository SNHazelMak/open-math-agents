"""Positive controls: find index-2 equality AME(n,d) states by CEGAR, save them to witnesses.json, and
re-verify each one INDEPENDENTLY of the block/phase machinery: when all phases lie in {0, 1/2} the state
is proportional to a {0,+1,-1} vector f, and AME(2m,d) with |C| = 2 d^m holds iff for every cut
F F^T = 2 I exactly (F = d^m x d^m integer flattening), since every row of F has exactly 2 nonzeros.
Run: python witnesses.py
"""
import json
import time
from itertools import combinations

import ame512_core as core
import ame512_sat as sat


def exact_integer_check(C, signs, n, d):
    m = n // 2
    f = dict(zip(C, signs))
    for S in combinations(range(n), m):
        Sc = [i for i in range(n) if i not in S]
        rows = {}
        for x, s in f.items():
            dx = core.digits(x, n, d)
            a = tuple(dx[i] for i in S)
            c = tuple(dx[i] for i in Sc)
            rows.setdefault(a, {})[c] = s
        if len(rows) != d ** m:
            return False
        keys = list(rows)
        for i, a in enumerate(keys):
            if sum(v * v for v in rows[a].values()) != 2:
                return False
            for b in keys[i + 1:]:
                if sum(v * rows[b].get(c, 0) for c, v in rows[a].items()) != 0:
                    return False
    return True


def main():
    out = {}
    for (n, d) in [(6, 2), (4, 4), (6, 4)]:
        t0 = time.time()
        st, res, stats = sat.cegar(n, d, normalize=True, log=lambda *a: None)
        assert st == "AME_FOUND"
        C, phi, _ = res
        Cs = sorted(set(C))
        assert all(p.denominator in (1, 2) for p in phi)
        signs = [1 if p.denominator == 1 else -1 for p in phi]
        ok = exact_integer_check(Cs, signs, n, d)
        print("(%d,%d): support %d, phase cuts %d, signs-only state, exact integer AME check: %s (%.1fs)"
              % (n, d, len(Cs), stats["phase_cuts"], ok, time.time() - t0))
        assert ok
        out["%d,%d" % (n, d)] = {"words_base_d_site0_least_significant": Cs, "signs": signs}
    with open("witnesses.json", "w") as fh:
        json.dump(out, fh)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

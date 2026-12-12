"""Targeted referee checks for draft_1.md; no (8,4) CNF is built or solved."""
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path

from pysat.card import EncType

import ame512_core as core
import ame512_sat as sat
from validate_small import twin_graphs


def word_digits(w, n, d):
    return tuple(w // d**i % d for i in range(n))


def gram_check(C, signs, n, d):
    """Check signed row inner products directly, without draft block machinery."""
    words = [word_digits(x, n, d) for x in C]
    assert len(set(words)) == len(C) == 2 * d ** (n // 2)
    assert all(0 <= x < d**n for x in C)
    assert len(signs) == len(C) and set(signs) <= {-1, 1}
    for S in combinations(range(n), n // 2):
        E = tuple(i for i in range(n) if i not in S)
        rows = {}
        for x, s in zip(words, signs):
            a = tuple(x[i] for i in S)
            b = tuple(x[i] for i in E)
            rows.setdefault(a, {})[b] = s
        assert len(rows) == d ** (n // 2)
        for a, b in combinations(rows, 2):
            assert sum(s * rows[b].get(c, 0) for c, s in rows[a].items()) == 0
        assert all(sum(s * s for s in r.values()) == 2 for r in rows.values())


def four_qubit_counterexample():
    supports = sat.enumerate_supports(4, 2, normalize=False)
    histogram = Counter()
    for C in supports:
        tg = twin_graphs(C, 4, 2)
        histogram[(bool(tg), any(not bip for _, bip, _ in tg.values()))] += 1
    print("(4,2) (has twins, has nonbipartite twin graph):", dict(sorted(histogram.items())))
    assert histogram == {(False, False): 2, (True, True): 8}
    for parity in (0, 1):
        C = [x for x in range(16) if x.bit_count() % 2 == parity]
        assert all(sum(a != b for a, b in zip(word_digits(x, 4, 2), word_digits(y, 4, 2))) != 1
                   for x, y in combinations(C, 2))
        assert tuple(C) in supports
        ok, _, blocks = core.check_support(C, 4, 2)
        assert ok
        eq, N, _ = core.phase_matrix(C, blocks)
        verdict, y = core.decide_phases(eq, N)
        # Recheck the odd integer cancellation without the draft verifier.
        assert verdict == "INFEASIBLE" and sum(y.values()) % 2 == 1
        assert all(sum(c * eq[j].get(i, 0) for j, c in y.items()) == 0 for i in range(N))
        print(f"  parity {parity}: {C}, certificate {y}")
        print("    signed blocks:", [(blocks[j], c) for j, c in y.items()])


def local_uniqueness_test():
    # Twin mates of p occur on two different components, never at one context.
    A = {(a, a, b, b, a ^ b) for a, b in product(range(2), repeat=2)}
    B = {tuple(v + 2 for v in u) for u in A}
    p, q, r = (0,) * 3, (1,) * 3, (2,) * 3
    W = {p + u for u in A | B} | {q + u for u in A} | {r + u for u in B}
    assert len(W) == 16
    assert all(sum(a != b for a, b in zip(x, y)) >= 3 for x, y in combinations(W, 2))
    for S in combinations(range(8), 4):
        E = tuple(i for i in range(8) if i not in S)
        key = lambda x, U: tuple(x[i] for i in U)
        slots = {x: (key(x, S), key(x, E)) for x in W}
        assert max(Counter(row for row, _ in slots.values()).values()) <= 2
        entries = set(slots.values())
        for a, b in entries:
            for a2, b0 in entries:
                for a0, b2 in entries:
                    if b0 == b and a0 == a:
                        assert (a2, b2) in entries
    # Completing the individual q and r context fibres does not assert a global extension.
    print("Two local twin mates on disjoint 4-components; 16 words pass min distance,"
          " fibre upper counts and closure for every present three-corner rectangle.")


def size_and_positive_checks():
    cases = [(4, 2, 1, True), (4, 2, 1, False), (6, 2, 1, True),
             (4, 4, 2, True), (6, 4, 2, True)]
    for n, d, dist, norm in cases:
        clauses, top = sat.encode(n, d, dmin=dist, normalize=norm)
        pred = sat.predicted_size(n, d, dmin=dist, normalize=norm)
        assert (top, len(clauses)) == (pred["total_vars"], pred["total_clauses"])
        print("Built size", (n, d, dist, norm), top, len(clauses))
        del clauses
    for card in (EncType.seqcounter, EncType.totalizer, EncType.sortnetwrk):
        pred = sat.predicted_size(8, 4, card=card)
        print("Target count only", card, pred["total_vars"], pred["total_clauses"])
    assert sat.predicted_size(8, 4, dmin=3)["dist_clauses"] == (4**8 * (8 * 3 + comb(8, 2) * 9)) // 2
    data = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    for k, vals in data.items():
        n, d = map(int, k.split(","))
        gram_check(vals["words_base_d_site0_least_significant"], vals["signs"], n, d)
        print("Archived signs pass direct all-cut Gram verification:", (n, d))
        if (n, d) == (6, 4):
            C = vals["words_base_d_site0_least_significant"]
            mindist = min(sum(a != b for a, b in zip(word_digits(x, n, d), word_digits(y, n, d)))
                          for x, y in combinations(C, 2))
            print("  distance minimum =", mindist)


def non_sign_control():
    # Synthetic equations only: not asserted to come from any OA or cut system.
    rows = [{0: 1, 1: 1, 2: -1, 3: -1}, {0: 1, 1: 1, 4: -1, 5: -1},
            {2: 1, 3: -1, 4: 1, 5: -1}]
    verdict, phase = core.decide_phases(rows, 6)
    assert verdict == "SOLVABLE"
    assert all((sum(c * phase[j] for j, c in row.items()) - Fraction(1, 2)).denominator == 1
               for row in rows)
    assert not any(all(sum(c * x[j] for j, c in row.items()) % 2 == 1 for row in rows)
                   for x in product((0, 1), repeat=6))
    print("Synthetic system requires more than signs, exact solution:", phase)


if __name__ == "__main__":
    four_qubit_counterexample()
    local_uniqueness_test()
    size_and_positive_checks()
    non_sign_control()

"""Replay the two finite data used by C1; run with Python -B."""

import sys
from itertools import combinations
from pathlib import Path

sys.dont_write_bytecode = True
source = Path(__file__).resolve().parents[3] / "aletheia" / "d92ee5fb-323e-4e01-afa9-c546b27d9322"
sys.path.insert(0, str(source))
import cayley
import pauli_rows as rows
import review_1_checks as referee


def verify_labels():
    tests = sorted({referee.orbit(frozenset(c)) for c in combinations(referee.ORDER, 4)} - {"0246"})
    assert tuple(tests) == rows.TESTS
    rot = [0]
    for bit in range(16):
        destination = referee.NEXT[referee.ORDER[bit // 2]]
        image = 2 * referee.ORDER.index(destination) + bit % 2
        rot += [mask | (1 << image) for mask in rot]
    union = set()
    totals = [0, 0, 0]
    for cut in tests:
        scalar, counts = referee.rows_for(tuple(map(int, cut)), rot)
        vector, stage = rows.cut_rows(rows.to_cut(cut))
        assert counts == [stage[0], stage[1], stage[3]]
        assert scalar == set(map(int, vector))
        union.update(scalar)
        totals = [a + b for a, b in zip(totals, counts)]
        print(f"{cut}: identical label sets, {len(scalar)} distinct")
    assert totals == [765900, 382956, 382732] and len(union) == 299140
    print(f"Raw, commuting, signed survivors: {totals}; retained union: {len(union)}")


if __name__ == "__main__":
    verify_labels()
    cayley.gauge(4, 2)
    referee.gauge()
    print("C1 finite data: PASS (integer and rational arithmetic)")

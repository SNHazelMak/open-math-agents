"""Check catalogue witnesses, snapshot reconciliation, and subgroup containment."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "67288686-1692-47aa-b62b-bfec5ca3de72"
LATE = HERE.parents[2] / "teams" / "60b1db30-7300-47e5-9b2c-e8fcac54d355" / "k2-close"


def rows(path):
    return [json.loads(line) for line in path.read_bytes().splitlines()]


def span(basis):
    subgroup = {0}
    for v in basis:
        assert v not in subgroup
        subgroup.update({u ^ v for u in subgroup})
    return subgroup


def mask(x):
    return sum(1 << i for i in range(8) if x & (3 << (2 * i)))


def complementary_sums(group):
    words = [(x, mask(x)) for x in sorted(group) if mask(x).bit_count() == 4]
    assert len({m for _, m in words}) == len(words)
    return [
        x ^ y for (x, a), (y, b) in combinations(words, 2) if a ^ b == 255
    ]


def main():
    catalogue = {
        f"{d}-{i:05d}": basis
        for d in range(5)
        for i, basis in enumerate(rows(BASE / f"unresolved{d}.jsonl"), 1)
    }
    prior_witness = {}
    for d, basis, witness in rows(BASE / "review_exclusions.jsonl"):
        assert d == len(basis)
        prior_witness[tuple(basis)] = witness
    previous = {}
    candidates = {}
    for key, basis in catalogue.items():
        group = span(basis)
        assert all(mask(v).bit_count() >= 4 for v in group - {0})
        sums = complementary_sums(group)
        if len(sums) != len(set(sums)):
            t, a, b, p, q = prior_witness.pop(tuple(basis))
            assert {0, t, a, b, p, q} <= group
            assert len({0, t, a, b, p, q}) == 6
            assert a ^ b == p ^ q == t
            assert mask(a) ^ mask(b) == mask(p) ^ mask(q) == 255
            assert all(mask(x).bit_count() == 4 for x in [a, b, p, q, p ^ a, p ^ b])
            previous[key] = basis
        else:
            candidates[key] = basis
    assert not prior_witness and len(previous) == 24

    # A direct obstruction independent of the filter traversal: every
    # candidate on the first four sites is close to a nonzero period.
    key = next(k for k, basis in candidates.items() if basis == [341, 682])
    group = span(candidates[key]) - {0}
    for digits in product(range(1, 4), repeat=4):
        x = sum(a << (2 * i) for i, a in enumerate(digits))
        assert min(mask(x ^ p).bit_count() for p in group) <= 3
    print("Independent direct rectangle obstruction:", key)

    ledger = rows(LATE / "ledger.jsonl")
    assert len(ledger) >= 24715
    assert Counter(r["frame"] for r in ledger[:24700]) == Counter(candidates.keys())
    assert all(candidates[r["frame"]] == r["basis"] for r in ledger[:24715])
    certificates = rows(HERE / "proofs.jsonl")
    assert all("s VERIFIED" in row["checker"] for row in certificates)
    assert {row["frame"] for row in certificates} == {
        row["frame"] for row in ledger[:24715] if row["result"] == "checked_UNSAT"
    }
    rank_one = {
        mask(row["basis"][0]).bit_count()
        for row in certificates[:9]
        if len(row["basis"]) == 1
    }
    assert rank_one == {4, 5, 6}
    high_weight = {}
    types = set()
    for key, basis in candidates.items():
        group = span(basis)
        if any(mask(v).bit_count() < 7 for v in group - {0}):
            continue
        d = len(basis)
        assert d <= 2
        if d == 2:
            # The nonzero kernel sizes at each site determine its rank.
            kernels = [
                group - {0} - {v for v in group if mask(v) & (1 << i)}
                for i in range(8)
            ]
            assert sum(map(len, kernels)) <= 3
            singletons = [next(iter(ker)) for ker in kernels if len(ker) == 1]
            assert len(singletons) == len(set(singletons))
            signature = (sum(len(ker) == 3 for ker in kernels), len(singletons))
            assert signature not in types
            types.add(signature)
        high_weight[key] = basis
    assert types == {(1, 0), (0, 0), (0, 1), (0, 2), (0, 3)}

    for n, filename, expected in [
        (24712, "open9.jsonl", [1, 2, 53, 1132, 14430]),
        (24715, "open11.jsonl", [1, 2, 51, 1132, 14430]),
    ]:
        latest = {r["frame"]: r["result"] for r in ledger[:n]}
        opened = {
            k: b for k, b in candidates.items()
            if latest[k] not in {"filter", "checked_UNSAT"}
        }
        assert [[k, b] for k, b in opened.items()] == rows(HERE / filename)
        histogram = Counter(map(len, opened.values()))
        assert [histogram[d] for d in range(5)] == expected
        assert all(opened[k] == b for k, b in high_weight.items())
        print(filename, expected, "after subgroup containment", sorted(high_weight))


if __name__ == "__main__":
    main()

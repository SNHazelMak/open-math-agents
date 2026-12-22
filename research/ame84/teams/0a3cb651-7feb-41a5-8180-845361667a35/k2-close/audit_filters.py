"""Independently replay ledger empty-rectangle certificates with Python sets."""
import json
from collections import Counter
from itertools import combinations, product
from pathlib import Path


def mask(x):
    return (x | (x >> 1)) & 0x5555


def possible(p, x):
    group = p | {x ^ y for y in p}
    sides = {}
    for a in group - {0}:
        m = mask(a)
        if m.bit_count() < 4:
            return False
        if m.bit_count() == 4:
            if m in sides:
                return False
            sides[m] = a
    diagonals = [a ^ sides[0x5555 ^ m] for m,a in sides.items()
                 if m < (0x5555 ^ m) and (0x5555 ^ m) in sides]
    return len(diagonals) == len(set(diagonals))


def replay(row):
    p = {0}
    for a in row["basis"]:
        p |= {x ^ a for x in p}
    i = int(row["method"].split("_")[-1]) - 1
    side = list(combinations(range(8),4))[i]
    def partners(indices):
        xs = [sum(a << (2*j) for a,j in zip(letters,indices)) for letters in product((1,2,3),repeat=4)]
        return [x for x in xs if possible(p,x)]
    xs,ys = partners(side),partners(sorted(set(range(8))-set(side)))
    assert not any(possible(p,x ^ y) for x in xs for y in ys),row
    return not xs or not ys


if __name__ == "__main__":
    counts = Counter()
    for line in Path(__file__).with_name("ledger.jsonl").read_text().splitlines():
        row = json.loads(line)
        if row["method"].startswith("empty_rectangle_"):
            counts[len(row["basis"]),replay(row)] += 1
    print(counts)

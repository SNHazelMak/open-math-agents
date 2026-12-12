"""Referee's four-projection search; no project code is used by the enumeration."""

import argparse
import importlib.util
import json
import sys
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TEAM = ROOT / "teams" / "55142a4b-9018-4cb8-bfb2-a2ffcfea2bf0" / "exact"
SWAP = (0x5555555555555555, 0x3333333333333333, 0x0F0F0F0F0F0F0F0F,
        0x00FF00FF00FF00FF, 0x0000FFFF0000FFFF, 0x00000000FFFFFFFF)


def indices(mask):
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit.bit_length() - 1


def adjoin(space, v):
    if space >> v & 1:
        return space
    shifted = space
    for bit in indices(v):
        mask, step = SWAP[bit], 1 << bit
        shifted = ((shifted & mask) << step) | ((shifted >> step) & mask)
    return space | shifted


def span(basis):
    answer = 1  # The set of vectors starts with {0}.
    for v in basis:
        answer = adjoin(answer, v)
    return answer


@lru_cache(maxsize=131072)
def plus(space, basis):
    for v in basis:
        space = adjoin(space, v)
    return space


def compress(v, pivot):
    return (v & ((1 << pivot) - 1)) | ((v >> (pivot + 1)) << pivot)


def prefix(normal):
    # Use columns in F2^7/<normal>, with the pivot coordinate eliminated.
    pivot = (normal & -normal).bit_length() - 1
    columns = tuple(compress((normal if p == pivot else 1 << p), pivot) for p in range(7))
    return columns[:1], columns[1:3], columns[3:5], columns[5:7]


def complete(fixed, planes):
    @cache
    def compatible(s):
        n = s.bit_count()
        if n == 64:
            return (1 << len(planes)) - 1
        if n == 32:
            return sum(1 << i for i, (w, _) in enumerate(planes) if w & s != w)
        if n == 16:
            return sum(1 << i for i, (w, _) in enumerate(planes) if w & s == 1)
        return 0

    assert span(v for block in fixed for v in block).bit_count() == 64
    possible = (1 << len(planes)) - 1
    for triple in combinations(fixed, 3):
        possible &= compatible(span(v for block in triple for v in block))
    counts = [0] * 4

    def visit(blocks, pair_spans, eligible, depth):
        if depth == 3:
            counts[depth] += eligible.bit_count()
            return
        while eligible:
            bit = eligible & -eligible
            counts[depth] += 1
            _, candidate = planes[bit.bit_length() - 1]
            child = eligible  # Include this plane again; omit only smaller choices.
            eligible ^= bit
            for s in pair_spans:
                child &= compatible(plus(s, candidate))
                if not child:
                    break
            if child:
                extra = tuple(plus(span(b), candidate) for b in blocks)
                visit((*blocks, candidate), (*pair_spans, *extra), child, depth + 1)

    initial_pairs = tuple(span((*a, *b)) for a, b in combinations(fixed, 2))
    visit(fixed, initial_pairs, possible, 0)
    return tuple(counts)


def independent_search():
    by_space = {}
    for a, b in combinations(range(1, 64), 2):
        s = span((a, b))
        assert tuple(indices(s)) == (0, *sorted((a, b, a ^ b)))
        by_space.setdefault(s, (a, b))
    planes = tuple(sorted(by_space.items()))
    assert len(planes) == 651

    # A positive quaternary-linear control. Multiplication by w on a binary
    # pair sends 1 -> w and w -> 1+w.
    def multiply_w(v):
        lo, hi = v & 0x15, (v >> 1) & 0x15
        return hi | ((lo ^ hi) << 1)

    qp = {span((v, multiply_w(v))) for v in range(1, 64)}
    assert len(qp) == 21
    control_fixed = ((1, 2), (4, 8), (16, 32), (21, 42))
    control_planes = tuple((w, basis) for w, basis in planes if w in qp)
    control = complete(control_fixed, control_planes)
    assert control == (21, 152, 462, 610)
    print("Positive control:", control, flush=True)

    counts = Counter()
    for normal in range(1, 128):
        blocks = prefix(normal)
        cols = sum(blocks, ())
        projected = {
            sum(((msg & v).bit_count() % 2) << i for i, v in enumerate(cols))
            for msg in range(64)
        }
        assert projected == {w for w in range(128) if (w & normal).bit_count() % 2 == 0}
        ranks = tuple(span(b).bit_count() for b in blocks)
        if ranks != (2, 4, 4, 4):
            continue
        kind = (normal & 1, sum(bool(normal & mask) for mask in (6, 24, 96)))
        result = complete(blocks, planes)
        assert result[-1] == 0
        counts[kind, result] += 1
    assert sum(counts.values()) == 117
    for (kind, result), n in sorted(counts.items()):
        print(f"{kind}: {n} hyperplanes, {result}", flush=True)
    print("Total prefixes:", tuple(sum(n * r[i] for (_, r), n in counts.items()) for i in range(4)))


def team_replay():
    spec = importlib.util.spec_from_file_location("team_mixed", TEAM / "mixed.py")
    mixed = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mixed)
    mixed.log = print  # Leave the archived progress.log untouched.
    sys.argv = [str(TEAM / "mixed.py"), "--replay"]
    mixed.main()
    summary = json.loads((TEAM / "summary.json").read_text(encoding="utf-8"))
    assert summary == {"classes": 0, "mass": 0, "methods": {}, "roots": 0}
    print("Team replay matched census.json; summary.json contains no phase claims.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser()
    parser.add_argument("--team-replay", action="store_true")
    if parser.parse_args().team_replay:
        team_replay()
    else:
        independent_search()

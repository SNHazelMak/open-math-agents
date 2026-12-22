"""Check ranks 0--3 by full multiset enumeration and explicit GL actions."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import json
import sys


def span(vectors):
    result = [0]
    for v in vectors:
        result += [v ^ u for u in result]
    return result


def wide_orbits(d):
    points = range(1, 1 << d)
    all_points = range(1, 32)
    spaces = [(a, b, a ^ b) for a, b in combinations(all_points, 2) if b < a ^ b]
    spaces += [(a,) for a in all_points] + [()]
    index = {s: i for i, s in enumerate(spaces)}
    allowed = [i for i, s in enumerate(spaces) if not s or s[-1] < 1 << d]
    actions = []
    for images in product(points, repeat=d):
        action = span(images)
        if len(set(action)) == 1 << d:
            actions.append({i: index[tuple(sorted(action[a] for a in spaces[i]))]
                            for i in allowed})

    active = [{u for u in points if any((a & u).bit_count() & 1 for a in s)} for s in spaces]
    seen = set()
    initial = set()
    long = set()
    for f in combinations_with_replacement(allowed, 8):
        if f in seen:
            continue
        periods = [sum((u in active[s]) << j for j, s in enumerate(f)) for u in points]
        if any(x.bit_count() < 3 for x in periods):
            continue
        if any((x | y).bit_count() < 5 for x, y in combinations(periods, 2)):
            continue
        images = {tuple(sorted(g[s] for s in f)) for g in actions}
        assert min(images) == f
        seen.update(images)
        initial.add(f)
        if all(x.bit_count() >= 4 for x in periods):
            long.add(f)
    return initial, long, index


def export_key(rows, index):
    result = []
    for site in range(8):
        a, b = (sum(((row >> (2*site + j)) & 1) << i
                    for i, row in enumerate(rows)) for j in range(2))
        result.append(index[tuple(sorted({a, b, a ^ b} - {0}))])
    return tuple(result)


if __name__ == '__main__':
    root = Path(__file__).resolve().parent
    replay = Path(sys.argv[1]) if len(sys.argv) > 1 else root / 'referee_replay'
    for d in range(4):
        initial, long, index = wide_orbits(d)
        raw = (replay / f'rank{d}.bin').read_bytes()
        stream = [tuple(raw[i:i+8]) for i in range(0, len(raw), 8)]
        assert len(stream) == len(initial) and set(stream) == initial
        lines = (root / f'unresolved{d}.jsonl').read_text().splitlines()
        assert Counter(export_key(json.loads(line), index) for line in lines) == Counter(long)
        print(f'rank {d}: {len(initial)} initial and {len(long)} distance-four orbits match as sets')

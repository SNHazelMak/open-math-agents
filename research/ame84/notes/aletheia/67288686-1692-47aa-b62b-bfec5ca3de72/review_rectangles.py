"""Exclude residual frames forcing an odd triangle of rectangle relations."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json


def site_mask(word):
    return (word | word >> 1) & 0x5555


def witness(periods):
    short = [(p, site_mask(p)) for p in periods if site_mask(p).bit_count() == 4]
    diagonals = {}
    for (p, s), (q, t) in combinations(short, 2):
        if s & t:
            continue
        diag = p ^ q
        if diag in diagonals:
            a, b = diagonals[diag]
            assert len({0, diag, a, b, p, q}) == 6
            assert site_mask(p ^ a).bit_count() == site_mask(p ^ b).bit_count() == 4
            assert not site_mask(p ^ a) & site_mask(p ^ b)
            return [diag, a, b, p, q]
        diagonals[diag] = p, q
    return None


if __name__ == '__main__':
    root = Path(__file__).resolve().parent
    count = Counter()
    remaining = []
    with (root / 'review_exclusions.jsonl').open('w', encoding='ascii', newline='\n') as out:
        for d in range(5):
            left = 0
            for row in (root / f'unresolved{d}.jsonl').read_text().splitlines():
                basis = json.loads(row)
                periods = [0]
                for p in basis:
                    periods += [p ^ x for x in periods]
                assert len(set(periods)) == 1 << d
                w = witness(periods)
                if w is None:
                    left += 1
                    continue
                count[d] += 1
                out.write(json.dumps([d, basis, w]) + '\n')
            remaining.append(left)
    print('additional exclusions:', [count[d] for d in range(6)])
    print('remaining:', remaining + [0])

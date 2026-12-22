"""Small independent arithmetic checks on the census and all final rank-five charts."""
from itertools import combinations
from pathlib import Path
import json
from filter import basis

ROOT = Path(__file__).resolve().parent


def weight(x):
    return ((x | x >> 1) & 0x5555).bit_count()


def independent(xs):
    rows = {}
    for x in xs:
        while x:
            i = x.bit_length()
            if i not in rows:
                rows[i] = x
                break
            x ^= rows[i]
    return rows


def span(vs):
    a = [0]
    for v in vs:
        a += [x ^ v for x in a]
    return a


def audit_lists():
    for d, n in enumerate([1, 5, 60, 1157, 23501]):
        rows = [tuple(json.loads(line)) for line in
                (ROOT / f'unresolved{d}.jsonl').read_text().splitlines()]
        assert len(rows) == n == len(set(rows))
        for f in rows:
            assert len(f) == d
            assert all(weight(x) >= 4 for x in span(f)[1:])
            assert len({(x | x >> 1) & 0x5555 for x in span(f)[1:] if weight(x) == 4}) == sum(
                weight(x) == 4 for x in span(f)[1:])
        print('residual', d, n)


def parity(x):
    return x.bit_count() & 1


def polys(generators):
    # Obtain a dual basis from a direct orthogonality test on all 65,536 words.
    low = [x for x in range(1, 65536) if weight(x) <= 4 and
           not any(parity(v & x) for v in generators)]
    rows = independent(low)
    assert len(rows) == 11
    vs = span(rows.values())
    assert len(set(vs)) == 2048
    eqs = independent(features[x] for x, v in enumerate(vs) if weight(v) <= 4)
    kernel = []
    for i in range(66):
        if i+1 in eqs:
            continue
        k = 1 << i
        for j in sorted(eqs):
            if parity(k & eqs[j]):
                k ^= 1 << (j-1)
        kernel.append(k)
    groups = {}
    for x, v in enumerate(vs):
        if weight(v) == 6:
            groups.setdefault((v | v >> 1) & 0x5555, []).append(x)
    for k in span(kernel)[1:]:
        q = [parity(m & k) for m in features]
        if all(sum(q[x] for x in ids) <= 16 for ids in groups.values()):
            yield vs, q


def no_graph(vs, q):
    for s in combinations(range(8), 4):
        mask = sum(3 << (2*i) for i in s)
        low = [i for i, v in enumerate(vs) if not v & ~mask]
        if len(low) == 16:
            break
    else:
        raise AssertionError('no full chart')
    low = span(independent(low).values())
    outside = [0]
    for i in range(11):
        if all((1 << i) ^ v not in low for v in outside):
            outside += [v ^ (1 << i) for v in outside]
    assert len(outside) == 128
    permitted = {}
    for t in outside[1:]:
        key = sum(q[t ^ x] << j for j, x in enumerate(low))
        zero = sum((weight(vs[t ^ x]) <= 4) << j for j, x in enumerate(low))
        permitted[t] = {f for f, active in tables.get(key, []) if not active & zero}
        if not permitted[t]:
            return True
    order = sorted(permitted, key=lambda t: len(permitted[t]))

    def solve(selected):
        if len(selected) == 128:
            return True
        # Branch by smallest current domain, unlike graph.cpp's fixed basis.
        nxt = None
        for t in order:
            if t in selected:
                continue
            choices = [f for f in permitted[t] if
                       all(f ^ g in permitted[t ^ x] for x, g in selected.items() if x)]
            if not choices:
                return False
            if nxt is None or len(choices) < len(nxt[1]):
                nxt = t, choices
            if len(choices) == 1 or len(selected) == 1:
                break
        t, choices = nxt
        return any(solve(selected | {t ^ x: f ^ g for x, g in selected.items()})
                   for f in choices)

    return not solve({0: 0})


if __name__ == '__main__':
    audit_lists()
    monomials = [sum(1 << i for i in inds) for k in (1, 2)
                 for inds in combinations(range(11), k)]
    features = [sum(1 << j for j, m in enumerate(monomials) if x & m == m)
                for x in range(2048)]
    linear = [sum(parity(i & j) << j for j in range(16)) for i in range(16)]
    tables = {}
    for f in range(0, 65536, 2):
        if parity(f):
            continue
        w = [(x ^ f).bit_count() for x in linear]
        key = sum((v % 4 == 2) << i for i, v in enumerate(w))
        active = sum((v != 8) << i for i, v in enumerate(w))
        tables.setdefault(key, []).append((f, active))
    data = (ROOT / 'more.bin').read_bytes()
    assert len(data) == 8*51
    trials = 0
    for i in range(0, len(data), 8):
        before = trials
        for vs, q in polys(basis(data[i:i+8], 5)):
            assert no_graph(vs, q)
            trials += 1
        assert trials > before
    assert trials == 65
    print('independent chart exclusions', trials)

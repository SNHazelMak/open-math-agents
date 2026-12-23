"""Check Ltw2 without running GAP: decode SmallGroups pc numbers, enumerate maps."""
import gzip
import os
from pathlib import Path
import re
from itertools import product
from functools import lru_cache


@lru_cache(None)
def codes(n):
    pkg = (Path(os.environ["LOCALAPPDATA"]) / "GAP-4.16.1" / "runtime" / "opt" /
           "gap-4.16.1" / "pkg" / "smallgrp" / "small2")
    with gzip.open(pkg / f"sml{n}.z.gz", "rt") as f:
        nums = f.read().split(":=", 1)[1].split(";", 1)[0]
    return list(map(int, re.findall(r"\d+", nums)))


def table(n, idx):
    # Relative orders are all 2. A nonzero flag consumes one base-n digit.
    code = codes(n)[idx-1]
    gs = [1 << j for j in range(n.bit_length()-2, -1, -1)]
    slots = [(x, x) for x in gs[:-1]]
    slots.extend((y, x) for x in gs for y in gs if y < x)
    digits = code >> len(slots)
    rels = {}
    for j, pair in enumerate(slots):
        if code & (1 << j):
            digits, rels[pair] = divmod(digits, n)
    assert not digits
    t = [bytes([0])]
    for x in reversed(gs):
        conj = [0]
        for y in range(1, x):
            last = y & -y
            conj.append(t[conj[y-last]][t[last][rels.get((last, x), 0)]])
        sq = rels.get((x, x), 0)
        t = [bytes(t[a % x][b] if a < x and b < x else
                   x + t[a-x][b] if b < x else
                   x + t[conj[a]][b-x] if a < x else
                   t[t[sq][conj[a-x]]][b-x] for b in range(2*x))
             for a in range(2*x)]
    identity = bytes(range(n))
    assert t[0] == identity and all(sorted(r) == list(identity) for r in t)
    assert all(t[t[i][j]] == row.translate(t[i] + bytes(range(n, 256)))
               for i in range(n) for j, row in enumerate(t))
    return tuple(t)


def centre(t):
    return [x for x in range(len(t)) if all(t[x][y] == t[y][x] for y in range(len(t)))]


def ord2(t, x):
    k = 1
    while x:
        x = t[x][x]
        k *= 2
        assert k <= len(t)
    return k


def autos(t):
    # Grow a generating tuple, extending a partial isomorphism by each
    # possible image of the next generator via right Cayley graph traversal.
    n = len(t)
    tags = [(ord2(t, x), sum(t[x][y] == t[y][x] for y in range(n)),
             sum(t[y][y] == x for y in range(n))) for x in range(n)]
    options = [[y for y in range(n) if tags[x] == tags[y]] for x in range(n)]
    domain = [0]
    maps = [bytes(n)]
    gens = []
    while len(domain) < n:
        g = min(set(range(n))-set(domain), key=lambda x: (len(options[x]), -tags[x][0]))
        gens.append(g)
        prev = domain[:]
        steps = []
        for x in domain:
            for h in gens:
                z = t[x][h]
                if x in prev and h != g:
                    continue
                new = z not in domain
                if new:
                    domain.append(z)
                steps.append((x, h, z, new))
        next_maps = []
        for old in maps:
            used = {old[x] for x in prev}
            for y in options[g]:
                if y in used:
                    continue
                f = bytearray(old)
                f[g] = y
                seen = used.copy()
                for a, b, c, new in steps:
                    v = t[f[a]][f[b]]
                    if new:
                        if v in seen or tags[v] != tags[c]:
                            break
                        seen.add(v)
                        f[c] = v
                    elif f[c] != v:
                        break
                else:
                    next_maps.append(bytes(f))
        maps = next_maps
    assert bytes(range(n)) in maps
    return maps


def central_maps(b, n):
    # Intersect commuting sets for successive generators, not all pairs.
    identity = bytes(range(n))
    span = {identity}
    gens = []
    central = b
    for f in b:
        if f in span:
            continue
        gens.append(f + bytes(range(n, 256)))
        central = [a for a in central if a.translate(gens[-1]) == bytes(a[i] for i in f)]
        queue = list(span)
        for a in queue:
            for g in gens:
                h = a.translate(g)
                if h not in span:
                    span.add(h)
                    queue.append(h)
    assert span == set(b)
    return central


def power2(x):
    return not (x & (x-1))


def perm_order(f):
    k = 1
    while f != bytes(range(len(f))):
        f = bytes(f[i] for i in f)
        k *= 2
        assert k <= 65536
    return k


def check(t, twists, direct=False):
    n = len(t)
    z = centre(t)
    e = max(ord2(t, x) for x in z)
    b = autos(t)
    if not power2(len(b)) and not direct:
        return []
    zb = central_maps(b, n)
    inv = [row.index(0) for row in t]
    inn = {bytes(t[t[inv[x]][a]][x] for a in range(n)) for x in range(n)}
    y = {x for x in range(n) if all(t[f[x]][inv[x]] in z for f in b)}
    assert len(y) == len(z) * len(inn.intersection(zb))
    if len(z) < n and power2(len(b)):
        assert len(y) >= 2 * len(z)
    result = []
    for twist in twists:
        blocks = [[x for x in z if k % ord2(t, x) == 0] for k in twist]
        m = list(product(*blocks))
        w = [f for f in zb if all(f[x] == x for block in blocks for x in block)]
        if not direct and (e <= max(twist) or max(perm_order(f) for f in w) != e):
            continue
        fixed = [v for v in m if all(all(f[x] == x for x in v) for f in b)]
        joint = {bytes(f[i] for i in a) for f in w for a in inn}
        numerator = (len(m)//len(fixed)) * (len(b)//len(joint))
        denominator = len(y)//len(z)
        if direct:
            # Literal multiplication in M semidirect B. Test each element
            # against all translations and all automorphisms.
            identity = bytes(range(n))
            zero = (0,)*len(twist)
            def mul(pair, other):
                v, f = pair
                u, g = other
                return tuple(t[x][f[h]] for x, h in zip(v, u)), g.translate(f + bytes(range(n, 256)))
            tests = [(u, identity) for u in m] + [(zero, g) for g in b]
            actual = {p for p in product(m, b) if all(mul(p, q) == mul(q, p) for q in tests)}
            assert actual == set(product(fixed, w))
            assert len(m)*len(b)*denominator == len(actual)*len(inn)*numerator
        result.append((twist, e, max(perm_order(f) for f in w) if power2(len(b)) else None,
                       len(b), len(w), numerator, denominator))
    return result


def bounded():
    # Every smaller source P occurs as a direct factor of P x C2^k of
    # order 64. Linear characters on the binary pc coordinates enumerate
    # index-two kernels. Recurse only for split kernels with exponent > 2
    # in the centre, since this is necessary already in the source.
    catalog = {table(64, i): i for i in range(1, 268)}
    todo = set(catalog)
    assert len(todo) == 267
    twists = [(2,), (4,), (2, 2), (8,)]
    for n in (64, 32, 16, 8):
        lower = set()
        hits = []
        count = 0
        for t in todo:
            z = centre(t)
            if len(z) == n or max(ord2(t, x) for x in z) <= 2:
                continue
            count += 1
            rows = check(t, twists)
            if rows:
                hits.append((catalog.get(t), rows))
            for mask in range(1,n):
                chi = [(x & mask).bit_count() % 2 for x in range(n)]
                if not any(chi[x] and ord2(t, x) == 2 for x in z):
                    continue
                ker = [x for x in range(n) if not chi[x]]
                if any(chi[t[x][y]] for x in ker for y in ker):
                    continue
                lower.add(tuple(bytes(ker.index(t[x][y]) for y in ker) for x in ker))
        print("bounded", n, "nonabelian tables E>2", count, "hits", sorted(hits), flush=True)
        assert sorted(i for i, rows in hits) == ([28, 30] if n == 64 else [])
        assert all([row[0] for row in rows] == [(2,), (2,2)] and
                   all(row[-2] == 2*row[-1] for row in rows) for i, rows in hits)
        todo = lower


def main():
    for n, idx in [(16,8),(64,28),(64,30),(128,45),(128,62),(128,68),(128,70)]:
        if n == 16:
            t = tuple(bytes(((i%8 + (3 if i >= 8 else 1)*(j%8))%8
                             + ((i ^ j) & 8)) for j in range(16)) for i in range(16))
        else:
            t = table(n, idx)
        rows = check(t, [(2,), (2,2)], direct=True)
        print("explicit", n, idx, rows, flush=True)
        if n == 128 and idx in (62,68,70):
            assert all(row[1] == row[2] == 4 and power2(row[3]) and
                       row[-2]*(1 if idx == 68 else 2) == row[-1] for row in rows)
        if n == 16:
            assert all(2*row[-2] == row[-1] for row in rows)
    for n in [1,2,4,8]:
        t = tuple(bytes((i+j)%n for j in range(n)) for i in range(n))
        print("cyclic", n, check(t,[(), (3,), (2,4), (6,)], direct=True))
    d8 = tuple(bytes((i + (-j if i & 4 else j)) % 4 + ((i ^ j) & 4)
                     for j in range(8)) for i in range(8))
    rows = check(d8, [(3,), (5,), (2,)], direct=True)
    assert all(r[3:] == (8, 2, 2, 2) for r in rows)
    print("D8", rows)
    c4c2 = tuple(bytes((i+j)%4 + ((i ^ j) & 4) for j in range(8)) for i in range(8))
    rows = check(c4c2, [(3,)], direct=True)
    assert rows[0][3:] == (8, 2, 4, 1)
    print("C4 x C2", rows)
    bounded()
    print("PASS")


if __name__ == "__main__":
    main()

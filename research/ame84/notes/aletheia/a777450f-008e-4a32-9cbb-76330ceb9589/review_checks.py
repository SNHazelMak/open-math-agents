"""Independent exact checks of the archived L/G atoms and signed J matrix."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import lcm
import os
from pathlib import Path
import sys

for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[var] = "1"
HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / "882ce4b8-508f-4f13-a6be-705e65039ac0"
sys.path.insert(0, str(PRIOR))
from referee_first_moment import (PAIRS, WORDS, column, kernel, label, orbits,
                                  pack, read_table, rotate, twice_adjust, walsh)

G = 0x4444
F = 1 << 16
TURN = (3, 0, 1, 2, 7, 4, 5, 6)
SHIFT = (3, 0, 1, 2, 4, 5, 6, 7)
REFLECT = (3, 2, 1, 0, 7, 6, 5, 4)


def phase(a, b):
    q, s = column(b, 0)
    r, t = column(a, q)
    k, u = column(a ^ b, 0)
    assert r == k
    return (s + t - u) % 4


LOCAL_PHASE = [[phase(a, b) for b in range(16)] for a in range(16)]


def bracket(a, b):
    return (LOCAL_PHASE[a][b] - LOCAL_PHASE[b][a]) % 4


def pauli_phase(u, v):
    return sum(LOCAL_PHASE[a][b] for a, b in zip(u, v, strict=True)) % 4


def encode(w):
    f = w[0] ^ w[2]
    assert f in (0, 4) and all(w[i] ^ w[j] == f for i, j in PAIRS)
    return (F if f else 0) + pack([w[j] for _, j in PAIRS])


def word(x):
    return label(WORDS[x % F], 4 * (x // F))


def rep(x):
    return x ^ G if x & 0x4000 else x


def perm(w, p):
    return tuple(w[i] for i in p)


def archive():
    packet, raw, scale, key = read_table(PRIOR / "extended_primal.json.gz", nested=True)
    p = list(map(int, packet["p_num"]))
    basis = orbits()  # The previous referee used literal computational columns.
    assert min(p) >= 0 and len(p) == len(basis) and sum(p) == int(packet["p_den"])
    masses = [0] * F
    for p_i, orbit in zip(p, basis, strict=True):
        for u, _ in orbit:
            masses[u] = p_i
    means = []
    for shift in (0, 4):
        l, r = kernel(shift)
        re, im = masses.copy(), [0] * F
        rotate(re, im, [a + b for a, b in zip(r, twice_adjust(basis, shift), strict=True)])
        re, im = walsh(re), walsh(im)
        rotate(re, im, l)
        assert not any(im)
        means.extend(Q(x, 4 * sum(p)) for x in re)
    a = [Q(raw[key(word(x))], scale) for x in range(2 * F)]
    assert all(m*m <= q for m, q in zip(means, a, strict=True))
    return a, means


def cell_orbits():
    maps = []
    for a, b, c in product(range(1, 16), repeat=3):
        basis = (a, b, 4, c)
        if any(bracket(basis[i], basis[j]) != bracket(1 << i, 1 << j)
               for i, j in combinations(range(4), 2)):
            continue
        images = [0]
        for k in basis:
            images.extend(k ^ v for v in images[:])
        assert len(set(images)) == 16
        maps.append(images)
    assert len(maps) == 48
    key = {(u, v): min((g[x], g[y]) for g in maps for x, y in ((u, v), (v, u)))
           for u, v in product(range(16), repeat=2)}
    assert len(set(key.values())) == 16
    return key


def check_packing(a):
    cell = cell_orbits()

    def hist(w):
        return tuple(sorted(cell[w[l], w[r]] for l, r in PAIRS))

    ids = [x for x in range(2 * F) if rep(x) == x]
    keys = {x: min(hist(word(x)), hist(word(x ^ G))) for x in ids}
    target = Counter()
    orbit_value = {}
    for x in ids:
        assert orbit_value.setdefault(keys[x], a[x]) == a[x] == a[x ^ G]
        target[keys[x]] += a[x]
    spans = Counter()
    size = Counter()
    tot = Q()
    for gens, s in json.loads((HERE / "packing.json").read_text()):
        weight = Q(s)
        assert weight > 0
        # The submitted file packs in the reverse nibble order.
        new = [(x & F) | pack([(x >> j) & 15 for j in (0, 4, 8, 12)]) for x in gens]
        space = {0}
        for x in new:
            assert x not in space and rep(x) == x
            assert all(not (pauli_phase(word(x), word(y)) & 1) for y in space)
            space |= {y ^ x for y in space}
        assert sum(x >= F for x in space) * 2 == len(space)
        for x in space:
            assert a[x] > 0
            spans[keys[x]] += weight
        tot += weight
        size[len(gens)] += 1
    assert tot == 1 and spans == target
    assert len(spans) == 14 and size == {3: 2, 4: 8, 5: 3}
    print("Independent incidence replay: 13 atoms, 14 occupied orbits including the anchor")


def covariance(a, m):
    centers, neg = {}, 0
    count = 0
    for x in range(2 * F):
        u = word(x)
        v = perm(u, TURN)
        y = encode(v)
        d = x ^ y
        h = pauli_phase(u, v)
        eps = -1 if (v[0] ^ v[4]) & 1 else 1
        assert m[y] == eps*m[x] and a[x] == a[y]
        v_s = perm(u, SHIFT)
        assert m[encode(v_s)] == (-1)**(v_s[0] & 1)*m[x]
        v_f = perm(u, REFLECT)
        assert m[encode(v_f)] == (-1)**sum((w & (w >> 2)).bit_count() for w in u)*m[x]
        gsign = (-1)**(pauli_phase(u, (4,)*8)//2)
        assert m[x ^ G] == gsign*m[x]
        if h & 1:
            continue
        s = eps * (-1)**(h//2)
        if d in (0, G):
            assert not a[x] or (s == 1 and m[d] == a[d] == 1)
            continue
        t = s*a[x]*m[d]
        pair = tuple(sorted((rep(x), rep(y))))
        assert centers.setdefault(pair, t) == t
        r2 = a[x]*(1-a[x])*(a[d]-m[d]*m[d])
        neg += t < 0 and t*t > r2
        count += 1
    assert count == 130560 and neg == 3168
    u = encode((0, 2, 0, 2, 2, 4, 2, 4))
    v = encode(perm(word(u), TURN))
    t = centers[tuple(sorted((rep(u), rep(v))))]
    delta = -Q(3, 8000)-t
    assert delta > 0 and delta*delta > a[u]*(1-a[u])*(a[u ^ v]-m[u ^ v]**2)
    print("Independent covariance replay: 3168 forced negatives, displayed strict bound, fixed cases")
    return centers


def test_full_section_zero_fill(a, centers):
    # On the anchor and the nonfixed rows, the recipe would be a border of disjoint 2x2 blocks.
    pairs = [(a[x], t) for (x, _), t in centers.items() if a[x]]
    assert all(5*abs(t) < q for q, t in pairs)
    bound = 1 - Q(5, 3)*sum(q for q, _ in pairs)
    assert bound < 0
    print("Full-H zero-fill recipe fails: upper bound on full nonfixed anchor Schur pivot:", bound)


def check_j(a, centers):
    A = (0, 2, 4, 6)
    B = (0, 2, 4, 6, 9, 11, 13, 15)
    ids = {f*F + pack(w) for f in (0, 1) for w in product(A, B, A, B)}
    ids = sorted({rep(x) for x in ids})
    rows = {x: {x: a[x], 0: a[x]} for x in ids if a[x]}
    rows[0].update({x: a[x] for x in rows})
    fixed = []
    active = list(rows)
    nonfixed = []
    neg = pairs = 0
    for x in ids:
        r = rep(encode(perm(word(x), TURN)))
        assert r in ids
        if r == x:
            if x and a[x]:
                fixed.append(x)
            continue
        if x > r:
            continue
        pairs += 1
        d = x ^ r
        assert d in ids
        t = centers[x, r]
        neg += t < 0
        if a[x]:
            nonfixed.extend((x, r))
        if t:
            for p, q in ((x, r), (x, d), (r, d)):
                assert q not in rows[p]
                rows[p][q] = rows[q][p] = t
    assert (len(ids), len(active), pairs, neg) == (1024, 377, 496, 56)
    for p in (SHIFT, REFLECT):
        mp = {x: rep(encode(perm(word(x), p))) for x in ids}
        assert set(mp.values()) == set(ids)
        for x in ids:
            assert a[x] == a[mp[x]]
            for y, t in rows.get(x, {}).items():
                assert rows[mp[x]][mp[y]] == t

    for x, row in rows.items():
        for y, t in row.items():
            if t:
                d = x ^ y
                assert rows[x][d] == rows[y][d] == t
                assert not (pauli_phase(word(x), word(y)) & 1)

    # Use actual companion entries (not a triangle-inequality estimate).
    scale = lcm(*(q.denominator for x in ids for q in (a[x], *rows.get(x, {}).values())))
    diag = {x: int(scale*a[x]) for x in ids}
    lower_bound = scale
    for x in ids[1:]:
        sparse = {y: int(scale*t) for y, t in rows.get(x, {}).items()}
        radius = sum(abs(diag[x ^ y] - sparse.get(y, 0)) for y in ids[1:] if y != x)
        lower_bound = min(lower_bound, scale-diag[x]-radius)
    margin = Q(lower_bound, scale)
    assert margin >= Q(620767452113, 1620000000000)

    # Generic sparse rational LDL; no closed-form two-row pivot is used here.
    assert set(nonfixed + fixed + [0]) == set(active)
    for x in nonfixed + fixed:
        row = rows.pop(x)
        pivot = row.pop(x)
        assert pivot > 0
        for y, v in row.items():
            del rows[y][x]
            for z, w in row.items():
                rows[y][z] = rows[y].get(z, Q()) - v*w/pivot
    pivot = rows[0][0]
    assert pivot > Q(171, 500)
    print("Signed J exact sparse LDL matches anchor:", pivot)
    print("Signed J exact companion diagonal-dominance margin:", margin)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    a, m = archive()
    check_packing(a)
    centers = covariance(a, m)
    check_j(a, centers)
    test_full_section_zero_fill(a, centers)
    print("PASS")

"""Independent arithmetic and PC-table checks for A1, using the saved raw records."""
import ast
from collections import Counter
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
import re

import numpy as np

base = Path(__file__).resolve().parent.parent


def text(folder, pattern):
    return "\n".join(p.read_text() for p in sorted((base / folder).glob(pattern)))


def hom(a, b):
    return prod(gcd(x, y) for x in a for y in b)


def pc_table(code, n):
    # Decode the power and commutator flags in GAP's CodePcgs format.
    l = n.bit_length() - 1
    gens = [n >> (j + 1) for j in range(l)]
    keys = [(g, g) for g in gens[:-1]] + [(g, h) for g in gens for h in gens if g > h]
    mask, code = code % (1 << len(keys)), code >> len(keys)
    rel = Counter()
    for i, key in enumerate(keys):
        if mask & (1 << i):
            code, rel[key] = divmod(code, n)
    assert not code
    m = np.array([[0]], dtype=np.int16)
    # Double H to H union gH. In a product x(gy), move x past g as g(x^g).
    for g in reversed(gens):
        perm = np.zeros(g, dtype=np.int16)
        for h in reversed(gens):
            if h >= g:
                break
            perm[h:2*h] = m[m[h, rel[g, h]], perm[:h]]
        assert np.array_equal(np.sort(perm), np.arange(g))
        top = m[perm]
        m = np.block([[m, g + top], [g + m, m[rel[g, g], top]]])
    return m


def closure(m, gens):
    group, seen = [0], {0}
    for x in group:
        for y in m[x, gens]:
            if y not in seen:
                group.append(y)
                seen.add(y)
    return group


def verify_table(m, z, exact):
    size = len(m)
    ints = np.arange(size)
    sq = m[ints, ints]
    centralizers = (m == m.T).sum(1)
    center = centralizers == size
    assert center.sum() == prod(z)
    order, order_mod_z = np.ones((2, size), dtype=int)
    p = ints
    for _ in range(size.bit_length()):
        order[p != 0] *= 2
        order_mod_z[~center[p]] *= 2
        p = sq[p]
    assert not np.any(p)
    for k in range(max(z).bit_length()):
        assert np.sum(center & (order <= 2**k)) == hom([2**k], z)
    if not exact:
        return
    # Choose a generating tuple from relatively rare, invariantly defined subsets.
    inv = np.column_stack([order, order_mod_z, centralizers, np.bincount(sq, minlength=size)])
    _, sig, counts = np.unique(inv, axis=0, return_inverse=True, return_counts=True)
    sig = sig.ravel()
    gs, group = [], {0}
    for g in np.argsort(counts[sig]):
        if g not in group:
            gs.append(g)
            group = set(closure(m, gs))
            if len(group) == size:
                break
    # For each possible image tuple, propagate through every edge of the Cayley graph.
    images = np.full((1, size), -1, dtype=np.int16)
    images[0, 0] = 0
    known = {0}
    for i, g in enumerate(gs):
        options = np.flatnonzero(sig == sig[g])
        images = np.repeat(images, len(options), axis=0)
        images[:, g] = np.tile(options, len(images) // len(options))
        known.add(g)
        queue = list(known)
        for x in queue:
            for y in gs[:i+1]:
                v = m[x, y]
                f = m[images[:, x], images[:, y]]
                if v in known:
                    ok = images[:, v] == f
                else:
                    images[:, v] = f
                    ok = sig[f] == sig[v]
                    queue.append(v)
                    known.add(v)
                if not np.all(ok):
                    images = images[ok]
    assert len(known) == size
    assert (np.sort(images, axis=1) == ints).all()
    # Commutation on the generating tuple is enough for equality of automorphisms.
    exp = 1
    for f in images:
        if np.array_equal(f[images[:, gs]], images[:, f[gs]]):
            p, e = f, 1
            while not np.array_equal(p, ints):
                p, e = p[p], 2*e
                assert e <= 1024
            exp = max(exp, e)
    return images, exp


def controls():
    for r, b, aut, t in [(4,1,8,4), (8,1,32,4), (8,4,512,64)]:
        # Dihedral group of order 2r times a cyclic group of order b.
        x = np.arange(2*r*b)
        a, s, c = x % r, x//r % 2, x//(2*r)
        m = (a[:,None]+(1-2*s[:,None])*a) % r + r*(s[:,None]^s) + 2*r*((c[:,None]+c) % b)
        autos, _ = verify_table(m, [2,b], True)
        z = (m == m.T).all(1)
        inv = (m == 0).argmax(1)
        twists = autos[np.all(z[m[inv,autos]], axis=1)]
        assert len(autos) == aut and len(twists) == t
        if b == 1:
            assert np.all(autos[:,z] == x[z])
        else:
            assert hom([2,2,4], [2,4]) == 128 > len(twists) >= hom([4,2], [2,4]) == 32
        print("D", 2*r, "x C", b, "Aut order", aut, "central twists", t)


def abelianization_test(m):
    inv = (m == 0).argmax(1)
    d = closure(m, np.unique(m[inv[m],m.T]))
    z = np.flatnonzero((m == m.T).all(1))
    dz = np.unique(m[z[:,None],d])
    assert (len(d), len(z), len(dz)) == (4,32,64)
    x = np.arange(len(m))
    for k in range(7):
        assert np.isin(x, d).sum() == len(d)*hom([2**k], [2,64])
        assert np.isin(x, dz).sum() == len(dz)*hom([2**k], [2,4])
        x = m[x,x]
    print("Counterexample to A1 line 160: P^ab=C2 x C64, W=C2 x C4, Z=C32")


def audit():
    controls()
    p4 = text("g15", "P4_check_small.out")
    filtered, conditions, raw = {}, Counter(), Counter()
    for line in re.findall(r"^SURVIVOR (.*)$", p4, re.M):
        n, i, z, good, q, v, t0, w, zi, mul = ast.literal_eval(line)
        raw[n] += 1
        assert q <= 512 * good < 512 * hom(mul, z)
        assert v+t0 <= 9 and 2**t0 == hom([max(max(z), w[0])] + w[1:], z)
        if (len(z) == 1 and max(w) < 4) or (n <= 16 and n*prod(z) != 512):
            continue
        conditions[n] += 1
        h = hom(w, z)
        if h < prod(z)*prod(zi):
            filtered[n, i, tuple(z)] = h, q, good
    print("P4", raw, "F1/F2", conditions, "strict A1", Counter(k[0] for k in filtered))
    assert len(filtered) == 21
    for line in re.findall(r"^maps (.*)$", text("g15", "P4_check_256_1.out"), re.M):
        _, i, z, w, zi, v, t0, aut, mul, good = ast.literal_eval(line)
        assert z == [4] and 512*good < aut*2 < 512*hom(mul,z)
        print("P4 prefix", i, "passes raw, fails exact; R =", good)
    p6 = text("g16", "P6_run1?.out")
    cuts = [tuple(map(int, s)) for s in re.findall(
        r"SUMMARY m=(\d+) ids (\d+)\.\.(\d+) nonabelian \d+ cheap-pairs (\d+) killed-new\s+(\d+) killed-raw (\d+) survivors (\d+)", p6)]
    assert [(m, a, b) for m, a, b, *_ in cuts] == [
        (7,1091,2328), (8,333,2500), (8,2501,6500), (8,6501,12000), (8,12001,28046)]
    assert all(t == x+y+r for _, _, _, t, x, y, r in cuts)
    left = [ast.literal_eval(x) for x in re.findall(r"^RAWSURV (\[.*?\])$", p6, re.M | re.S)]
    exact = [ast.literal_eval(x.replace("false", "False")) for x in
             re.findall(r"^EXACT (.*)$", text("g16", "P6_ex?.out"), re.M)]
    assert len(left) == len(exact) == sum(row[-1] for row in cuts) == 5
    assert {x[1] for x in left} == {x[1] for x in exact}
    assert all(x[-2:] == [0, False] for x in exact)
    print("P6", cuts, "zero good maps", sorted(x[1] for x in left))
    census = text("g16", "P5_check_?.out")
    pairs = {}
    for a, spec in re.findall(r"^BEGIN (\d+) (.*)$", census, re.M):
        n, i, z = ast.literal_eval(spec)
        pairs[int(a)] = n, i, tuple(z)
    assert len(pairs) == len(filtered) and set(pairs.values()) == set(filtered)
    pa = text("g16", "P5_ver1_A?.out")
    first = {(a,b):(o,e,f) for a,b,o,e,f in (map(int, row) for row in
        re.findall(r"^V (\d+) (\d+) (\d+) true (\d+) \d+ (\d+)$", pa, re.M))}
    pb = text("g16", "P5_ver1_B?.out")
    second = {(a,b):(o,e,f,p,q) for a,b,o,e,f,p,q in (map(int, row) for row in
        re.findall(r"^W \[ (\d+), (\d+) \] (\d+) (\d+) (\d+) (\d+) \w+ (\d+) true$", pb, re.M))}
    border = set(map(int, re.findall(r"(\d{20,})", text("g17", "A1_check1.g"))))
    checks, seen, mass, marks, counts = set(), set(), Counter(), Counter(), Counter()
    for row in re.findall(r"^ROW (\d+) (\d+) (\d+) (\d+) (\d+) ", census, re.M):
        a, b, length, code, order = map(int, row)
        n, i, z = key = pairs[a]
        h, q, good = filtered[key]
        assert length * order == h*q
        assert order >= 1024 and order & (order-1) == 0
        assert code not in seen and (a,b) not in checks
        seen.add(code)
        checks.add((a,b))
        mass[key] += Fraction(q, order)
        marks[key] += length
        counts[n*prod(z)] += 1
        o, e, f = first[a,b]
        assert (o, e) == (order, max(z)) and f <= e
        assert ((a,b) in second) == (f == e)
        if f == e:
            assert second[a,b][:3] == (o,e,f) and second[a,b][-1] < e
        assert (code in border) == (order == 1024)
        m = pc_table(code, n*prod(z))
        result = verify_table(m, z, code in border)
        if code in border:
            autos, exp = result
            assert len(autos) == order and exp == f
            print("PC", code, "Aut order", len(autos), "Aut centre exponent", exp)
            if z == (32,):
                abelianization_test(m)
    assert len(checks) == len(first) == 469 and len(second) == 112 and len(border) == 6
    for key, (h, q, good) in filtered.items():
        assert mass[key] == good and marks[key] == h*good
    print("P5 all", len(mass), "masses agree,", sum(marks.values()), "marked,", counts, "by order")
    print("First decline", len(checks)-len(second), "second", len(second))
    print("A1 INDEPENDENT PASS")


if __name__ == "__main__":
    audit()

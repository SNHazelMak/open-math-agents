"""Independent table calculations for N1; run from this directory with py -B."""
import ast
import gzip
import os
import re
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

small = (Path(os.environ["LOCALAPPDATA"]) / "GAP-4.16.1" / "runtime" /
         "opt" / "gap-4.16.1" / "pkg" / "smallgrp" / "small2")


def codes(n):
    data = gzip.open(small / ("sml64.z.gz" if n == 64 else "col1.z.gz")).read().decode()
    return ast.literal_eval(re.search(rf"SMALL_GROUP_LIB\[ {n} \] :=\s*(\[.*?\]);", data, re.S)[1])


def pc(n, code):
    # GAP CodePcgs: bits for nonidentity squares and commutators,
    # followed by their normal forms as base-n digits.
    g = [n >> i for i in range(1, n.bit_length())]
    keys = [(a, a) for a in g[:-1]] + [(a, b) for a in g for b in g if a > b]
    tail = code >> len(keys)
    values = {(1, 1): 0}
    for j, key in enumerate(keys):
        values[key] = 0
        if (code >> j) & 1:
            tail, values[key] = divmod(tail, n)
    assert tail == 0
    # Extend the tail by one leading generator x at a time. Conjugation
    # sends y to y[y,x]. Left multiplication by x is then immediate.
    m = [[0]]
    for a in reversed(g):
        conj = [0]
        for b in range(1, a):
            h = 1 << (b.bit_length() - 1)
            conj.append(m[m[h][values[a, h]]][conj[b-h]])
        sq = values[a, a]
        m = [m[i] + [a+x for x in m[conj[i]]] for i in range(a)] + [
            [a+x for x in m[i]] + m[m[sq][conj[i]]] for i in range(a)]
    assert all(len(set(row)) == n for row in m)
    assert all(m[m[x][y]][z] == m[x][m[y][z]] for x in g for y in range(n) for z in range(n))
    return m


def maps(src, dst, mark=None, onto=None, inject=False):
    # Images on successive normal-form tails determine all elements.
    # Check square and conjugation relations before extending the tail.
    n, d = len(src), len(dst)
    sq = defaultdict(list)
    for y in range(d):
        sq[dst[y][y]].append(y)
    def visit(f):
        a = len(f)
        if a == n:
            if inject or len(set(f)) == d:
                yield f
            return
        relations = [(f[b], f[src[b][a]-a]) for b in (1 << j for j in range(a.bit_length()-1))]
        for y in sq[f[src[a][a]]]:
            if mark is not None and mark[y] != onto[a]:
                continue
            if inject and y in f:
                continue
            if all(dst[u][y] == dst[y][v] for u, v in relations):
                yield from visit(f + tuple(dst[y][z] for z in f))
    return visit((0,))


def order8(quaternion):
    m = pc(8, 7+32*(1+8+64) if quaternion else 4+32)
    assert len(centre(m)) == 2
    assert sum(m[x][x] == 0 for x in range(1, 8)) == (1 if quaternion else 5)
    return m


def centre(m):
    return [x for x, row in enumerate(m) if all(row[y] == t[x] for y, t in enumerate(m))]


def covers(big):
    # Recount the first successor and lift screen by labelled epimorphisms,
    # not by a list of subgroups, GAP stabilizers, or a prior list of IDs.
    qs = [(q, order8(q == 4)) for q in (3, 4)]
    aut = {q: list(maps(h, h, inject=True)) for q, h in qs}
    print("target automorphism orders", {q: len(a) for q, a in aut.items()})
    raw = pre = passed = examined = 0
    first = Counter()
    lifts, pool = Counter(), Counter()
    signatures = defaultdict(list)
    sources = {(i, q) for i, q, _ in big}
    finalists = (60, 62, 202, 205)
    checks = Counter()
    for i, code in enumerate(codes(64), 1):
        m = pc(64, code)
        z = centre(m)
        if len(z) == 64:
            continue
        inv = [x for x in z if m[x][x] == 0]
        ok = len(z) >= 8 and len(inv) >= 4
        pre += ok
        for q, h in qs:
            epi = list(maps(m, h))
            kernels = {tuple(x for x in range(64) if not f[x]): f for f in epi}
            assert len(epi) == len(aut[q]) * len(kernels)
            raw += len(kernels)
            for N, f in kernels.items():
                node = len({f[x] for x in z}) == 2 and sum(x in N for x in inv) >= 4
                if node or (i, q) in sources:
                    l = sum(next(maps(m, m, f, tuple(a[t] for t in f), True), None) is not None
                            for a in aut[q])
                    if (i, q) in sources:
                        pool[q, l] += 1
                if not ok:
                    assert not node
                    continue
                examined += 1
                if not node:
                    continue
                passed += 1
                r = sum(1 for _ in maps(m, m, f, f, True))
                first[8*r] += 1
                if r & (r-1):
                    continue
                split = any(f[x] for x in inv)
                lifts[q, l, split] += 1
                signatures[i, q, 8*r].append((q, l, split))
                if i in finalists and q == 3:
                    initial = next(iter(kernels.values()))
                    assert any(next(maps(m, m, f, tuple(a[t] for t in initial), True), None)
                               for a in aut[q])
                    relative = list(maps(m, m, f, f, True))
                    assert any(b[c[x]] != c[b[x]] for b in relative
                               for c in relative for x in range(64))
                    # The two noncentral reflection classes are interchanged
                    # by every outer automorphism. Count involutions above them.
                    above = []
                    for x in (2, 4):
                        mark = tuple(h[h[x][t]][x] for t in f)
                        perms = list(maps(m, m, f, mark, True))
                        assert len(perms) == r
                        above.append(sum(all(b[y] == j for j, y in enumerate(b)) for b in perms))
                    assert above[0] != above[1]
                    checks[i, r, tuple(sorted(above))] += 1
    print("raw, prefilter groups, filtered kernels, node-pass", raw, pre, examined, passed)
    print("first order histogram", sorted(first.items()))
    print("2-power first orders: Q, lifts, split", sorted(lifts.items()))
    print("30 pairs: Q and lift order", pool)
    print("final source, relative order, involutions over two reflections", checks)
    joined = Counter()
    for key, count in big.items():
        results = signatures[key]
        assert count <= len(results)
        if count != len(results):
            assert len(set(results)) == 1, (key, count, results)
        joined.update(results[:count])
    print("big signatures joined on source, Q, first order: Q, lift order, split", joined)


def edge():
    # In dimension 9 the twelve transvections act in two commuting sets
    # of six. For cocycles, (g-1)f(h)=(h-1)f(g) on cross-factor pairs.
    def rank(rows):
        pivots = {}
        for x in rows:
            while x and x.bit_length() in pivots:
                x ^= pivots[x.bit_length()]
            if x:
                pivots[x.bit_length()] = x
        return len(pivots)
    mats = []
    for side in range(2):
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                mat = [0]*9
                for k in range(3):
                    mat[(i*3+k, k*3+i)[side]] = 1 << (j*3+k, k*3+j)[side]
                mats.append(mat)
    principal = rank(row for mat in mats for row in mat)
    nullity = 108-rank((mats[g][k] << (9*h)) ^ (mats[h][k] << (9*g))
                       for g in range(6) for h in range(6,12) for k in range(9))
    print("principal dimension, commuting-relation nullity", principal, nullity)
    assert principal == nullity == 9


def exceptional():
    # For V:C with V=F3^2 and C faithful of order 8, complements are
    # V-conjugate. Induced actions on C come from its GL2(3) normalizer.
    gl = [(a,b,c,d) for a,b,c,d in product(range(3), repeat=4) if (a*d-b*c) % 3]
    def mul(x,y):
        a,b,c,d = x
        e,f,g,h = y
        return ((a*e+b*g)%3,(a*f+b*h)%3,(c*e+d*g)%3,(c*f+d*h)%3)
    identity = (1,0,0,1)
    inv = {x: next(y for y in gl if mul(x,y) == identity) for x in gl}
    results = {}
    for a,b in product(gl, repeat=2):
        subgroup = {identity}
        while True:
            extension = subgroup | {mul(g,x) for x in subgroup for g in (a,b)}
            if len(extension) > 8 or extension == subgroup:
                break
            subgroup = extension
        if len(subgroup) != 8 or len(extension) != 8:
            continue
        if mul(a,b) == mul(b,a):
            continue
        c = sorted(subgroup)
        kind = "D8" if sum(mul(x,x) == identity for x in c) == 6 else "Q8"
        acts = [tuple(mul(mul(y,x),inv[y]) for x in c) for y in gl]
        normalizer = [t for t in acts if set(t) == subgroup]
        results[tuple(c)] = (kind, len(normalizer)//8, len(set(normalizer)))
    print("GL2(3) subgroups: type, outer order of base, induced order", Counter(results.values()))
    assert set(results.values()) == {("D8", 2, 8), ("Q8", 6, 24)}


def recursion():
    # G=S3 x_C2 P is C3 semidirect P. Enumerate all images of the generator
    # of C3 and of the pc generators of P, checking the full relations in G.
    counts = Counter()
    orders = Counter()
    for n, data in [(2, [0]), (4, [5, 0]), (8, [3+32*(2+8), 1+32, 4+32, 0, 7+32*(1+8+64)]),
                    (16, codes(16))]:
        for code in data:
            p = pc(n, code)
            for f in maps(p, [[0, 1], [1, 0]]):
                g = [[p[x % n][y % n] + n*((x//n+(-1)**f[x % n]*(y//n)) % 3)
                      for y in range(3*n)] for x in range(3*n)]
                r = list(maps(p, p, f, f, True))
                # All subgroups of order 3 lie in this normal Sylow subgroup.
                # Extensions of maps on P need to preserve the action on C3.
                sign = f*3
                res = list(maps(p, g, sign, f, True))
                assert all(len({x % n for x in t}) == n for t in res)
                assert 2*len(res) == 6*len(r)
                assert set(res) == {tuple(a[x]+n*(j*f[x]) for x in range(n))
                                    for j in range(3) for a in r}
                counts[n] += 1
                orders[6*len(r)] += 1
    print("S3 fibre counts", counts, "orders", orders)


def graph(q):
    edges = defaultdict(set)
    def add(x, y):
        edges[x].add(y)
        edges[y].add(x)
    def pendant(x, n):
        for _ in range(n):
            y = len(edges)
            add(x, y)
            x = y
    for x in range(len(q)):
        edges[x]
    for u, row in enumerate(q):
        for j in range(1, 5):
            pendant(u, j)
        for j in range(1, len(q)):
            a, b = len(edges), len(edges)+1
            add(u, a)
            add(a, b)
            add(b, row[j])
            pendant(a, 1)
            pendant(b, j+4)
    # Individualize the identity. A discrete equitable refinement proves
    # trivial point stabilizer. Repeat at all possible images and test maps.
    def refine(i):
        colors = [int(x == i) for x in edges]
        while len(set(colors)) < len(edges):
            keys = [(colors[x], tuple(sorted(colors[y] for y in edges[x]))) for x in edges]
            ids = {k: j for j, k in enumerate(sorted(set(keys)))}
            assert len(ids) > len(set(colors))
            colors = [ids[k] for k in keys]
        return colors
    base = refine(0)
    for i in range(len(q)):
        colors = refine(i)
        inv = {c: j for j, c in enumerate(colors)}
        perm = [inv[c] for c in base]
        assert perm[:len(q)] == q[i]
        assert all({perm[y] for y in edges[x]} == edges[perm[x]] for x in edges)
    return len(edges), len(q)


def recount():
    text = Path("N1_check_lambda64.out").read_text()
    rows = re.findall(r"\[ 64, (\d+) \] Q=\[ 8, (\d+) \] \|Lambda\| over its covers:\s*(\[[\d,\s]+\])", text)
    print("group/quotient pairs", len(rows), "source groups", len({i for i, q, l in rows}),
          Counter((int(q), x) for i, q, l in rows for x in ast.literal_eval(l)))
    text = Path("N1_check_cover64.out").read_text()
    cols = re.findall(r'SURVIVOR \[ 64, (\d+), \[ 8, (\d+) \] \] rec\(\s*fate := "big",\s*keys := (\[[\[\]\d,\s]+\]),\s*level := 2', text)
    assert {(i,q) for i,q,_ in cols} == {(i,q) for i,q,_ in rows}
    print("raw big rows", len(cols), Counter((ast.literal_eval(c)[1][0],ast.literal_eval(c)[2][0]) for i,q,c in cols))
    ids = [(n, int(l.split()[1])) for n in range(2,121)
           for f in Path(r"..\..\search\out").glob(f"ag_{n}_*.txt") for l in f.read_text().splitlines() if " zl " in l]
    print("centreless IDs in external census", len(set(ids)))
    return Counter((int(i), int(q), ast.literal_eval(c)[1][0]) for i,q,c in cols)


if __name__ == "__main__":
    big = recount()
    groups = [[[(x+y) % n for x in range(n)] for y in range(n)] for n in range(1,6)]
    groups += [[[x ^ y for x in range(4)] for y in range(4)], order8(False), order8(True)]
    print("graph (vertices, |Aut|)", [graph(q) for q in groups])
    edge()
    exceptional()
    recursion()
    covers(big)
    print("DONE")

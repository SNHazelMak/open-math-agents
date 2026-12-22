"""Independent small-cover check. Run in g13 with py -B -u N1f_ver1_check.py."""
import ast
import gzip
import re
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "g12"))
import N1_ver2_check as old


def groups(n, p):
    if p == 2:
        codes = old.codes(n)
    else:
        text = gzip.open(old.small / {81: "col2.z.gz", 243: "col5.z.gz"}[n]).read().decode()
        codes = ast.literal_eval(re.search(rf"SMALL_GROUP_LIB\[ {n} \] :=\s*(\[.*?\]);", text, re.S)[1])
    g = [1]
    while p*g[-1] < n:
        g.append(p*g[-1])
    for i, code in enumerate(codes, 1):
        if p == 2:
            yield i, g, old.pc(n, code)
            continue
        # Collect (a^i u)(a^j v) = a^(i+j) (u^(a^j)) v in successive pc tails.
        keys = [(a, a) for a in g[:0:-1]] + [(a, b) for a in g[::-1] for b in g[::-1] if a > b]
        tail, bits = divmod(code, 1 << len(keys))
        rel = {(1, 1): 0}
        for j, key in enumerate(keys):
            rel[key] = 0
            if (bits >> j) & 1:
                tail, rel[key] = divmod(tail, n)
        assert tail == 0
        m = [[0]]
        for a in g:
            phi = [0]
            for y in range(1, a):
                b = max(t for t in g if t <= y)
                phi.append(m[m[b][rel[a, b]]][phi[y-b]])
            rows = []
            for x in range(a*p):
                k, u = divmod(x, a)
                row = []
                for j in range(p):
                    v = m[rel[a, a]][u] if k+j >= p else u
                    row.extend(((k+j) % p)*a + t for t in m[v])
                    u = phi[u]
                rows.append(row)
            m = rows
        assert all(len(set(row)) == n for row in m)
        assert all(m[m[x][y]][z] == m[x][m[y][z]] for x in g for y in range(n) for z in range(n))
        yield i, g, m


def check(n, p, abelian=False):
    total = eligible = extremal = 0
    hist = Counter()
    equal = []
    for i, g, m in groups(n, p):
        inv = [row.index(0) for row in m]
        elts = range(n)
        def power(x):
            return m[x][x] if p == 2 else m[m[x][x]][x]
        def comm(x, y):
            return m[m[x][y]][inv[m[y][x]]]
        def central(x, u):
            return all(comm(x, y) in u for y in g)
        def conj(x):
            return tuple(m[m[x][y]][inv[x]] for y in elts)
        def maps(choices, inject):
            def visit(f):
                a = len(f)
                if a == n:
                    yield f
                    return
                for y in choices[a]:
                    if (inject and y in f) or power(y) != f[power(a)]:
                        continue
                    if any(m[f[b]][y] != m[y][f[m[b][a]-a]] for b in g if b < a):
                        continue
                    ext = tuple(m[y][z] for z in f)
                    yield from visit(f + ext + (() if p == 2 else tuple(m[y][z] for z in ext)))
            yield from visit((0,))

        # Every normal subgroup in a p-group is reached by central order-p steps.
        layer = {frozenset([0])}
        while layer:
            next_layer = set()
            for N in layer:
                if not abelian and all(central(x, N) for x in g):
                    continue
                if abelian or len(N)*p**4 <= n:
                    for x in elts:
                        if x not in N and power(x) in N and central(x, N):
                            lifts = {m[x][v] for v in N}
                            if p == 3:
                                lifts.update(m[m[x][x]][v] for v in N)
                            next_layer.add(N | lifts)
                if not abelian and len(N) == 1:
                    continue
                total += 1
                C = {x for x in N if central(x, {0})}
                M = {x for x in N if central(x, C) and all(m[x][y] == m[y][x] for y in N)}
                R = set(maps({a: [m[a][y] for y in N] for a in g}, True))
                hom = [f for f in maps(dict.fromkeys(g, C), False) if all(f[x] == 0 for x in N)]
                S = {tuple(m[x][f[x]] for x in elts) for f in hom}
                I = {conj(x) for x in N}
                assert len(S) == len(hom) and S <= R and I <= R
                assert I & S == {conj(x) for x in M}
                assert len(I)*len(C) == len(N) and len(R)*len(M) % (len(S)*len(N)) == 0
                assert all(s[x] == x for x in N for s in S)
                assert all(s[m[x][y]] == m[s[x]][s[y]] for x in g for s in S for y in g)
                for b in R:
                    assert {b[x] for x in C} == C
                    assert all(m[inv[x]][b[x]] in N for x in elts)
                    if n <= 32 or R == S:
                        back = [0]*n
                        for x in elts:
                            back[b[x]] = x
                        assert all(tuple(b[s[back[x]]] for x in elts) in S for s in S)
                if R == S:
                    assert all(b[c[x]] == c[b[x]] for c in map(conj, g) for b in R for x in g)
                if len(N) == len(C):
                    continue
                hist[len(R)//len(S)] += 1
                if R == S:
                    equal.append((i, sorted(N), len(R)))
                rank = sum(power(x) == 0 for x in C)
                order_p = next(x for x in C if x and not power(x))
                line = {0, order_p, m[order_p][order_p]}
                pd = sum(all(f[a] in line for a in g) for f in hom)
                d = 0
                while p**d < pd:
                    d += 1
                assert p**d == pd and len(S) >= rank**d
                rem = len(R)
                while rem % p == 0:
                    rem //= p
                if rank >= pd and R != S and rem == 1:
                    eligible += 1
                    assert len(R) >= len(S)*max(p, len(N)//len(M)) >= p**(d*d+1)
                    extremal += len(R) == p**(d*d+1)
            layer = next_layer
    print(n, "incl. abelian and endpoint kernels" if abelian else "nonabelian quotient, proper nontrivial kernel",
          total, "noncentral", sum(hist.values()), sorted(hist.items()), "R=S", equal,
          "rank and strict p-group filters", eligible, "bound attained", extremal)


if __name__ == "__main__":
    old.exceptional()
    old.edge()
    old.recursion()
    check(16, 2, True)
    for n, p in [(16, 2), (32, 2), (81, 3), (64, 2), (243, 3)]:
        check(n, p)
    print("DONE")

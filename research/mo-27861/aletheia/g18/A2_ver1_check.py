"""Lightweight independent verification of A2 controls and SmallGroups records."""
from itertools import permutations, product
from pathlib import Path


def table(elements, mul):
    xs = list(elements)
    ids = {x: i for i, x in enumerate(xs)}
    return [[ids[mul(x, y)] for y in xs] for x in xs]


def compose(f, g):
    return tuple(f[j] for j in g)


def compose_table(perms):
    return table(sorted(perms), compose)


def dihedral(n, shift=0):
    def mul(x, y):
        i, j = x
        k, l = y
        return ((i + (-1)**j * k + shift * j * l) % n, j ^ l)
    return table(product(range(n), range(2)), mul)


def expiry(g, x):
    i, y = 1, x
    while y:
        i += 1
        y = g[y][x]
    return i


def isos(g, h, gens):
    assert len(g) == len(h)
    choices = [[y for y in range(len(h)) if expiry(g, x) == expiry(h, y)] for x in gens]
    for images in product(*choices):
        # Right Cayley edges must intertwine. Consistency and bijectivity suffice.
        seen = {0: 0}
        queue = [0]
        ok = True
        for x in queue:
            for a, b in zip(gens, images):
                u, v = g[x][a], h[seen[x]][b]
                if u not in seen:
                    queue.append(u)
                    seen[u] = v
                elif seen[u] != v:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            assert len(seen) == len(g)
            if len(set(seen.values())) == len(g):
                yield tuple(seen[x] for x in range(len(g)))


def p4_mul(x, y):
    a, b, t = x
    i, j, u = y
    if t:
        i, j = 5*i + 8*j, (i + j) % 2
    return ((a+i) % 16, b ^ j, t ^ u)


s3, d8, q8 = dihedral(3), dihedral(4), dihedral(4, 2)
v4 = table(range(4), lambda i, j: i ^ j)
c8 = table(range(8), lambda i, j: (i+j) % 8)
p4 = table(product(range(16), range(2), range(2)), p4_mul)
p4target = table(product(range(8), range(4), range(2)),
                 lambda x, y: (d8[x[0]][y[0]], (x[1]+y[1]) % 4, x[2] ^ y[2]))
for name, g, gens, target, tgens in [
    ("S3", s3, [1, 2], s3, [1, 2]), ("D8", d8, [1, 2], d8, [1, 2]),
    ("C8", c8, [1], v4, [1, 2]), ("V4", v4, [1, 2], s3, [1, 2]),
    ("Q8", q8, [1, 2], compose_table(permutations(range(4))), [1, 9]),
    ("P4", p4, [1, 4], p4target, [8, 16, 2, 1])
]:
    aut = compose_table(isos(g, g, gens))
    assert next(isos(target, aut, tgens), None) is not None
    fixed = len(g) == len(aut) and next(isos(g, aut, gens), None) is not None
    assert fixed == (name in ("S3", "D8"))
    print(f"{name}: |Aut|={len(aut)}, target isomorphic, fixed={fixed}")
assert sum(all(s3[x][y] == s3[y][x] for y in range(6)) for x in range(6)) == 1
assert {s3[s3[s3[x][y]][s3[x].index(0)]][s3[y].index(0)] for x in range(6) for y in range(6)} == {0, 2, 4}

odd, binary = min(3**9, 5**8), 2**11
numbers = [binary, 2*72*2**7, odd, 6*odd, 8*odd, 128*binary, 6*2**22]
assert numbers == [2048, 18432, 19683, 118098, 157464, 262144, 25165824]
assert numbers == sorted(set(numbers))
assert 512*binary > 8*odd and 5**8 > 8*odd
print("Thresholds:", numbers)

root = Path(__file__).resolve().parents[2] / "search" / "out"
edges = {}
counts = [0, 0, 0]
odd_total = odd_noncyclic = 0
for n in range(1, 512):
    nr = int((root / f"nr_{n}.txt").read_text())
    p = next((k for k in range(2, n+1) if n % k == 0), None)
    m = n
    while p and m % p == 0:
        m //= p
    odd_power = p and p != 2 and m == 1 and n > p
    i = 1
    while i <= nr:
        chunk = root / f"ag_{n}_{i}.txt"
        rows = chunk.read_text().splitlines()
        assert tuple(map(int, chunk.with_suffix(".txt.done").read_text().split()[:3])) == (n, i, i+len(rows)-1)
        assert rows
        for row in rows:
            a, b, flag, size, c, d, z = row.split()
            assert (int(a), int(b)) == (n, i)
            assert flag in {"ok", "cyc", "zl", "big"}
            counts[0] += 1
            if flag == "zl":
                counts[1] += n < 128
                counts[2] += n < 144
            if flag == "ok":
                assert int(size) == int(c)
                edges[n, i] = (int(c), int(d))
            if odd_power:
                odd_total += 1
                if flag != "cyc":
                    odd_noncyclic += 1
                    s = int(size)
                    assert s > 0
                    while s % p == 0:
                        s //= p
                    assert s > 1, row
            i += 1
    assert i == nr+1
assert counts == [92804, 95, 104]
print("Records, centreless 2..127 and 2..143:", counts)
print("Odd prime power orders (degree >= 2):", odd_total,
      "records;", odd_noncyclic, "noncyclic; none with same-prime Aut")
loops = set()
for g in edges:
    path = set()
    while g in edges and g not in path:
        path.add(g)
        g = edges[g]
    if g in path:
        assert edges[g] == g
        loops.add(g)
assert (8, 3) in loops and edges[8, 2] == (8, 3)
print("Identified edges:", len(edges), "fixed points:", len(loops), "nonconstant cycles: 0")
print("A2 VER1 PASS")

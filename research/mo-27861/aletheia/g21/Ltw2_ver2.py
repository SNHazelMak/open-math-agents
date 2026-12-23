"""Independent edge checks. Use ver1 only for reading binary pc presentations."""
from itertools import product
from math import lcm

from Ltw2_ver1 import table


def metacyclic(n, m, u, h):
    # x^n = 1, y^m = x^h, y x y^-1 = x^u.
    assert pow(u, m, n) == 1 and (u - 1) * h % n == 0
    return tuple(bytes(((i + pow(u, a, n) * j + h * ((a + b) // m)) % n)
                       + n * ((a + b) % m)
                       for b in range(m) for j in range(n))
                 for a in range(m) for i in range(n))


def orbit(t, gens):
    words = {0: ()}
    queue = [0]
    for x in queue:
        for i, g in enumerate(gens):
            y = t[x][g]
            if y not in words:
                words[y] = words[x] + (i,)
                queue.append(y)
    return words


def automorphisms(t, orders):
    domain = range(len(t))
    tags = [(orders[x], sum(t[x][y] == t[y][x] for y in domain),
             sum(t[y][y] == x for y in domain)) for x in domain]
    gens = []
    words = {0: ()}
    while len(words) < len(t):
        gens.append(min(set(domain) - words.keys(),
                        key=lambda x: (tags.count(tags[x]), -orders[x])))
        words = orbit(t, gens)
    for x in gens[:]:
        shorter = [g for g in gens if g != x]
        if len(orbit(t, shorter)) == len(t):
            gens = shorter
    words = orbit(t, gens)
    choices = [[y for y in domain if tags[y] == tags[x]] for x in gens]
    for images in product(*choices):
        if len(orbit(t, images)) != len(t):
            continue
        f = bytearray(len(t))
        for x, w in list(words.items())[1:]:
            v = 0
            for i in w:
                v = t[v][images[i]]
            f[x] = v
        if all(f[t[x][g]] == t[f[x]][v] for g, v in zip(gens, images) for x in domain):
            yield bytes(f)


def compose(f, g):
    return g.translate(f + bytes(range(len(f), 256)))


def perm_order(f):
    unseen = set(range(len(f)))
    order = 1
    while unseen:
        i = next(iter(unseen))
        size = 0
        while i in unseen:
            unseen.remove(i)
            size += 1
            i = f[i]
        order = lcm(size, order)
    return order


def check(t, twists):
    n = len(t)
    domain = range(n)
    z = {x for x in domain if all(t[x][i] == t[i][x] for i in domain)}
    orders = [len(orbit(t, (x,))) for x in domain]
    e = lcm(*(orders[x] for x in z))
    b = set(automorphisms(t, orders))
    zb = {f for f in b if all(compose(f, g) == compose(g, f) for g in b)}
    inv = [row.index(0) for row in t]
    inn = {bytes(t[t[x][i]][inv[x]] for i in domain) for x in domain}
    assert inn <= b
    fixed = {x for x in domain if all(t[inv[x]][f[x]] in z for f in b)}
    y = len(fixed) // len(z)
    assert len(fixed) == len(z) * len(zb & inn)
    if n & (n - 1) == 0:
        for f in zb:
            assert all(f[x] == x for x in z if orders[x] <= 2)
            d = [t[inv[x]][f[x]] for x in domain]
            assert set(d) <= z
            assert all(d[t[x][i]] == t[d[x]][d[i]] for x in domain for i in domain)
            assert all(f[f[x]] == t[t[x][t[d[x]][d[x]]]][d[d[x]]] for x in domain)
            limit = e // 2 if n == len(z) and e >= 4 else e
            p = bytes(domain)
            for _ in range(limit):
                p = compose(f, p)
            assert p == bytes(domain)
        if n != len(z) and len(b) & (len(b) - 1) == 0:
            assert y >= 2
    rows = []
    for twist in twists:
        m = list(product(*([x for x in z if k % orders[x] == 0] for k in twist)))
        mf = [a for a in m if all(all(f[x] == x for x in a) for f in b)]
        w = {f for f in zb if all(f[x] == x for x in z if lcm(*twist) % orders[x] == 0)}
        joint = {compose(f, g) for f in w for g in inn}
        # Realize the group on the P-fibre of each chosen generator of the twist,
        # plus the identity fibre. Compare actual commuting permutations.
        def lift(a, f):
            return (f,) + tuple(compose(t[x], f) for x in a)

        def commute(p, q):
            return all(compose(u, v) == compose(v, u) for u, v in zip(p, q))

        tests = [lift((0,) * len(twist), f) for f in b] + [lift(a, bytes(domain)) for a in m]
        perms = {lift(a, f) for a in m for f in b}
        assert len(perms) == len(m) * len(b)
        center = {p for p in perms if all(commute(p, q) for q in tests)}
        assert center == {lift(a, f) for a in mf for f in w}
        assert len(perms) * y * len(mf) * len(joint) == len(center) * len(inn) * len(m) * len(b)
        rows.append((len(m) // len(mf), len(b) // len(joint), y, lcm(*map(perm_order, w))))
    return len(z), e, len(b), rows


if __name__ == "__main__":
    twists = [(), (2,), (3,), (4,), (2, 2), (6,), (2, 3), (6, 2)]
    count = 0
    for n, m in [(2, 1), (4, 1), (8, 1), (16, 1), (2, 2), (3, 2), (4, 2),
                 (6, 2), (8, 2), (9, 2), (4, 4), (5, 4), (9, 3), (7, 3)]:
        for u in range(1, n):
            for h in range(n) if m > 1 else [0]:
                if pow(u, m, n) == 1 and (u - 1) * h % n == 0:
                    result = check(metacyclic(n, m, u, h), twists)
                    count += len(twists)
                    if (n, m, u, h) in [(4, 2, 3, 0), (8, 2, 3, 0), (4, 2, 1, 0)]:
                        print((n, m, u, h), result)
    print("metacyclic presentation/twist tests, including repeated isomorphism types:", count)
    for n, i in [(64, 28), (64, 30), (128, 45), (128, 62), (128, 68), (128, 70)]:
        result = check(table(n, i), [(2,), (3,), (4,), (2, 2)])
        print(n, i, result)
        if i in [62, 68, 70]:
            assert result[:3] == (4 if i == 68 else 8, 4, 256)
            assert result[3][0] == result[3][3] == (1, 4 if i == 68 else 2, 4, 4)
        if n == 64:
            for moved, outer, y, ew in result[3][::3]:
                assert moved * outer == 2 * y and ew == result[1] == 4
    print("PASS")

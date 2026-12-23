"""Independent finite models for Lop. No GAP process or external packages."""

from itertools import product
from math import gcd


def nonsplit():
    # x^81=y^9=1, x^y=x^10. Store x^a y^b as (a,b).
    def mul(g, h):
        return ((g[0] + (1 - 9 * g[1]) * h[0]) % 81, (g[1] + h[1]) % 9)

    def q(g):
        return g[0] % 9, g[1]

    def basis(u, v):
        return gcd(u[0]*v[1] - u[1]*v[0], 9) == 1

    G = list(product(range(81), range(9)))
    one, x, y = G[0], (1, 0), (0, 1)
    powers = {}
    for g in G:
        row = [one]
        for _ in range(81):
            row.append(mul(row[-1], g))
        assert row[-1] == one
        powers[g] = row
    z = powers[x][9]
    Z = [g for g in G if all(mul(g, h) == mul(h, g) for h in (x, y))]
    assert Z == powers[z][:9] and mul(x, y) == mul(mul(y, x), z)
    short = [g for g in G if powers[g][9] == one]
    assert not any(basis(u, v) for u, v in product(short, repeat=2))
    # Inverting x but fixing z violates the ninth-power relation.
    assert powers[powers[x][80]][9] != z

    na = ni = checked = 0
    for u, v in product(G, short):
        if not basis(u, v) or mul(u, v) != mul(v, powers[u][10]):
            continue

        def f(g):
            return mul(powers[u][g[0]], powers[v][g[1]])

        na += 1
        if (u, v) == (x, y) or (f(u), f(v)) != (x, y):
            continue
        ni += 1
        F = {g: f(g) for g in G}
        assert all(F[F[g]] == g and F[mul(g, h)] == mul(F[g], F[h])
                   for g in G for h in (x, y))
        # Search for genuine eigenlifts directly, without projection operators.
        cent = next(s for s in (1, -1) if F[z] == powers[z][s % 81])
        lifts = [(g, s) for g in G for s in (1, -1)
                 if q(g) != one and F[g] == powers[g][s % 81]]
        for g, s in lifts:
            if s != cent:
                assert powers[g][9] == one
        (a, i), (b, j) = next((a, b) for a, b in product(lifts, repeat=2)
                               if basis(a[0], b[0]))
        assert i*j == cent and -1 in (i, j, cent)
        def word(r, s, k):
            return mul(mul(powers[a][r % 81], powers[b][s % 81]), powers[z][k % 9])

        seen = set()
        for r, s, k in product(range(9), repeat=3):
            g = word(r, s, k)
            seen.add(g)
            assert F[g] == word(i*r, j*s, cent*k)
            checked += 1
        assert seen == set(G)
    assert (na, ni) == (4374, 81)
    print("C81:C9 |Aut|", na, "involutions", ni, "normal forms checked", checked)


def lines():
    # Strict, noncharacteristic intermediate B in an elementary abelian group.
    G = list(product(range(3), repeat=2))
    nonzero = G[1:]

    def linear(u, v, a, b):
        return tuple((a*r+b*s) % 3 for r, s in zip(u, v))

    def table(u, v):
        return tuple(linear(u, v, a, b) for a, b in G)

    maps = {table(u, v) for u, v in product(nonzero, repeat=2)}
    inv = {f for f in maps if list(f) != G and all(f[G.index(f[i])] == g
                                                  for i, g in enumerate(G))}
    assert len(inv) == 13
    Bs = {frozenset(linear(u, u, a, 0) for a in range(3)) for u in nonzero}
    for B in Bs:
        graded = set()
        for u, v in product(B - {G[0]}, set(G) - B):
            for i, j in [(1, -1), (-1, 1), (-1, -1)]:
                h = {linear(u, v, a, b): linear(u, v, i*a, j*b) for a, b in G}
                graded.add(tuple(h[g] for g in G))
        stabilizing = {f for f in inv if all(f[G.index(g)] in B for g in B)}
        assert graded == stabilizing and len(stabilizing) == 7
    print("C3 x C3 involutions", len(inv), "noncharacteristic lines", len(Bs),
          "graded per line", len(graded))


nonsplit()
lines()
print("PASS")

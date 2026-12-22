"""All actions, not orbit representatives. No GAP, census or imported C5 data."""
from collections import Counter
from itertools import product


def full_count(n, action, apply):
    """For m=2 count all generating triples that satisfy the split relations."""
    def mul(g, h):
        i, j, k = g
        u, v, w = h
        if k:
            u, v = apply(action, (u, v))
        return ((i + u) % n, (j + v) % 2, k ^ w)

    one = (0, 0, 0)
    elts = list(product(range(n), range(2), range(2)))
    invol = [x for x in elts if x != one and mul(x, x) == one]
    (i, j), (u, v) = action
    seen, count = set(), 0
    for g in elts:
        if g in seen:
            continue
        cyc = [one]
        z = g
        while z != one:
            cyc.append(z)
            z = mul(z, g)
        seen.update(cyc[1::2])
        if len(cyc) != n:
            continue
        subgroup = set(cyc)
        for k in range(1, n, 2):
            x = cyc[k]
            for y in invol:
                if y in subgroup or mul(x, y) != mul(y, x):
                    continue
                rx = mul(cyc[k * i % n], y if j else one)
                ry = mul(cyc[k * u % n], y if v else one)
                for t in invol:
                    # <x,y> = <x> union <x>y has index two.
                    if t in subgroup or mul(t, y) in subgroup:
                        continue
                    if mul(x, t) == mul(t, rx) and mul(y, t) == mul(t, ry):
                        count += 1
    return count


def check(a, b):
    n, m = 2**a, 2**b
    order = 2*n*m
    basis = ((1, 0), (0, 1))
    points = list(product(range(n), range(m)))
    # Choose the two images using only their orders and generation modulo 2.
    xs = [p for p in points if p[0] % 2]
    ys = [p for p in points if m*p[0] % n == 0 and p[1] % 2]
    autos = list(product(xs, ys))

    def apply(f, p):
        (i, j), (u, v) = f
        x, y = p
        return ((x*i + y*u) % n, (x*j + y*v) % m)

    def commute(f, g):
        return (apply(f, g[0]) == apply(g, f[0])
                and apply(f, g[1]) == apply(g, f[1]))

    actions = [f for f in autos if (apply(f, f[0]), apply(f, f[1])) == basis]
    bounds, ratios, hits = [], Counter(), []
    for f in actions:
        lifts = sum(apply(f, (i, j)) == (-i % n, -j % m) for i, j in points)
        central = sum(commute(f, g) for g in autos)
        bounds.append(lifts * central)
        if bounds[-1] > order:
            continue
        assert m == 2
        size = full_count(n, f, apply)
        assert size % bounds[-1] == 0
        ratios[size / order] += 1
        if size == order:
            hits.append(f)
    if m == 2:
        target = ((1+n//4, 1), (n//2, 1))
        assert target in hits
        for f in hits:
            assert any(all(apply(g, apply(target, p)) == apply(f, apply(g, p))
                           for p in basis) for g in autos)
    print(f"{a},{b}: actions={len(actions)} min_stab/order={min(bounds)/order:g}"
          f" survivor_ratios={dict(ratios)} hits={hits}")
    return len(actions), len(hits)


if __name__ == "__main__":
    for a, b in [(4, 1), (4, 2), (4, 3)]:
        check(a, b)
    results = [check(s-b, b) for b in range(1, 4) for s in range(8, 12)]
    print("in-scope actions and hits:", tuple(map(sum, zip(*results))))

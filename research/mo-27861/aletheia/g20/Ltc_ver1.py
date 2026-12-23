"""Independent finite checks using tuples of generator images, including P=1."""
from collections import Counter
from itertools import product


def types(n, lo=1):
    if not n:
        yield ()
    for j in range(lo, n + 1):
        for tail in types(n - j, j):
            yield (2**j,) + tail


def add(x, y, orders):
    return tuple((a + b) % d for a, b, d in zip(x, y, orders))


def literal_aut_count(orders, torsion):
    zero = (0,) * len(orders)
    states = Counter({frozenset([zero]): 1})
    for d in orders:
        new = Counter()
        for subgroup, count in states.items():
            for x in torsion[d]:
                cosets = set(subgroup)
                y = zero
                for _ in range(1, d):
                    y = add(y, x, orders)
                    if y in subgroup:
                        break
                    cosets.update(add(y, z, orders) for z in subgroup)
                if len(cosets) == d * len(subgroup):
                    new[frozenset(cosets)] += count
        states = new
    return sum(states.values())


def aut_count(orders, torsion):
    # Earlier chosen images generate a subspace of the next allowed image
    # modulo 2 since the generator orders are sorted in ascending order.
    ans = 1
    for j, d in enumerate(orders):
        lifts = Counter(tuple(i % 2 for i in x) for x in torsion[d])
        assert len(set(lifts.values())) == 1
        ans *= (len(lifts) - 2**j) * next(iter(lifts.values()))
    return ans


def cyclic_successor(q, twist):
    units = [u for u in range(q) if u % 2]
    hom = product(*([i for i in range(q) if d*i % q == 0] for d in twist))
    group = list(product(hom, units))

    def mul(left, right):
        x, u = left
        y, v = right
        return tuple((a + u*b) % q for a, b in zip(x, y)), u*v % q

    one = ((0,) * len(twist), 1)
    if twist == (2,) and q >= 4:
        assert all(all(u*i % q == i for i in x) for x, u in group)
        squares = [mul(g, g) for g in group]
        t2 = squares.count(one)
        t4 = sum(mul(g, g) == one for g in squares)
        assert t2**2 >= 4*t4  # at least two direct C2 factors
    if q == 2 and twist == (2, 2):
        assert len(group) == 4 and all(mul(g, g) == one for g in group)
    if q == 4 and twist == (4,):
        assert len(group) == 8 and any(mul(g,h) != mul(h,g) for g in group for h in group)
    return len(group)


twists = [(2,), (4,), (8,), (2, 2)]
counts = Counter()
for n in range(11):
    for orders in types(n):
        elements = list(product(*(range(d) for d in orders)))
        torsion = {d: [x for x in elements if all(i*d % q == 0 for i, q in zip(x, orders))]
                   for d in set(orders) | {2, 4, 8}}
        aut = aut_count(orders, torsion)
        if n <= 5:
            assert aut == literal_aut_count(orders, torsion)
        distinct = len(set(orders)) == len(orders)
        assert (aut & (aut - 1) == 0) == distinct
        if distinct:
            log_aut = n - len(orders) + 2*sum(j * (d.bit_length()-1)
                                               for j, d in enumerate(reversed(orders)))
            assert aut == 2**log_aut
        else:
            assert aut % 3 == 0
        if 1 <= n <= 8:
            counts['types'] += 1
            counts['distinct'] += distinct
        for twist in twists:
            maps = list(product(*(torsion[d] for d in twist)))
            f = len(maps) * aut
            if n == 0:
                assert aut == len(maps) == f == 1
                print("P=1, A=", twist, "Aut=Hom=F=1")
                continue
            if len(orders) == 1 and (f <= 2**n or n <= 2):
                assert cyclic_successor(orders[0], twist) == f
            expected = len(orders) == 1 and (twist == (2,) or (n == 1 and len(twist) == 1))
            assert f >= 2**n and (f == 2**n) == expected
            if n <= 8 and distinct:
                counts['checked'] += 1
                counts['nonincreasing'] += expected
                counts['fixed'] += expected and n == 1
                counts['exits'] += expected and n > 1
assert counts == dict(types=66, distinct=24, checked=96, nonincreasing=10, fixed=3, exits=7)
print("Through order 256:", dict(counts))
print("PASS corrected claim through 1024; literal subgroup enumeration through 32")

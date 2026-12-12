"""Count GL(2,5) orbits of degree-eight candidate generators."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod
from random import Random

from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

from .team_algebraic_r8_exact import PTS, add
from .team_algebraic_r9_macaulay import gram, modular_rank, norm_power


REL = [d for d in PTS if d <= add((0, 0), d, -1)]


def act(d, t):
    v = transform(d, t)
    return min(v, add((0, 0), v, -1))


def transform(d, t):
    a, b, c, e = t
    x, y = d
    return (a * x + b * y) % 5, (c * x + e * y) % 5


def orbits(pending, actions):
    out = []
    while pending:
        rep = min(pending)
        orbit = {rep}
        stack = [rep]
        while stack:
            x = stack.pop()
            for g in actions:
                y = g(x)
                if y not in orbit:
                    orbit.add(y)
                    stack.append(y)
        assert orbit <= pending
        pending -= orbit
        out.append(orbit)
    return out


def degree_eight(linear, quadratic, labels):
    n2 = norm_power(PTS, 2)
    linear_class = {a: i for i, orbit in enumerate(linear) for a in orbit}
    quadratic_class = {a: i + len(linear) for i, orbit in enumerate(quadratic) for a in orbit}
    support = {}
    for i, (d, e) in enumerate(labels):
        for key, value in gram(d, e, n2).items():
            support.setdefault(key, []).append((i, value))

    @lru_cache(maxsize=None)
    def split(indices):
        return {((indices[i], indices[j]),
                 tuple(x for k, x in enumerate(indices) if k not in (i, j)))
                for i, j in combinations(range(4), 2)}

    rng = Random(9)
    raw = sorted(support)
    monomials = set(norm_power(PTS, 4))
    # A finite coefficient selection suffices for a dual obstruction.
    while len(monomials) < len(PTS) * 1000 + 2200:
        (a, b), (c, d) = rng.choices(raw, k=2)
        monomials.add((tuple(sorted(a + c)), tuple(sorted(b + d))))

    monomials = sorted(monomials)
    rows = [{} for _ in range(len(linear) + len(quadratic))]
    rhs = {}
    for k, (a, b) in enumerate(monomials):
        if a == b:
            rhs[k] = 24 // prod(factorial(num) for num in Counter(a).values())
        coeff = Counter()
        for (h1, h2), (a1, a2) in product(split(a), split(b)):
            left, right = (h1, a1), (h2, a2)
            if left in n2:
                for j, v in support.get(right, ()):
                    coeff[linear_class[j]] += n2[left] * v
            for i, u in support.get(left, ()):
                for j, v in support.get(right, ()):
                    coeff[quadratic_class[min(i, j), max(i, j)]] += u * v
        for i, value in coeff.items():
            if value:
                rows[i][k] = value

    # The QQ witness may be supported on a small modular pivot-column set.
    pivots = {}
    p = 1009
    for row in [*rows, rhs]:
        reduced = {j: c % p for j, c in row.items() if c % p}
        while reduced:
            j = min(reduced)
            if j not in pivots:
                inv = pow(reduced[j], -1, p)
                pivots[j] = {k: c * inv % p for k, c in reduced.items()}
                break
            factor = reduced[j]
            for k, c in pivots[j].items():
                value = (reduced.get(k, 0) - factor * c) % p
                if value:
                    reduced[k] = value
                else:
                    reduced.pop(k, None)
    print(f"degree-eight selected columns: {len(monomials)}; modular ranks "
          f"{modular_rank(rows, p)}/{len(pivots)}", flush=True)
    columns = {j: k for k, j in enumerate(sorted(pivots))}
    width = len(columns)
    matrix = [{columns[j]: c for j, c in row.items() if j in columns}
              for row in [*rows, rhs]]
    matrix[-1][width] = 1
    system = DomainMatrix(dict(enumerate(matrix)), (len(matrix), width + 1), ZZ)
    reduced, denominator, exact_pivots = system.rref_den()
    if width in exact_pivots:
        print("degree-eight selection did not produce a dual", flush=True)
        return
    entries = reduced.to_dok()
    original = sorted(columns)
    dual = {original[j]: int(entries.get((i, width), 0)) for i, j in enumerate(exact_pivots)}
    assert all(sum(row.get(j, 0) * v for j, v in dual.items()) == 0 for row in rows)
    assert sum(rhs.get(j, 0) * v for j, v in dual.items()) == denominator != 0
    print(f"degree-eight exact rational coefficient dual verified on all {len(rows)} "
          f"orbit sums; {sum(v != 0 for v in dual.values())} nonzero entries", flush=True)
    for j, v in dual.items():
        if v:
            a, b = monomials[j]
            encode = lambda side: tuple(5 * x + y for x, y in side)
            print(encode(a), encode(b), f"{v}/{denominator}")


def check_five(linear, quadratic, labels):
    weights = {(0, 0, 0, 0): -10, (0, 0, 0, 1): -21,
               (0, 0, 1, 1): 6, (0, 0, 1, 2): 3, (0, 0, 1, 5): 30}
    n2 = norm_power(PTS, 2)
    residuals = [gram(d, e, n2) for d, e in labels]
    splits = {}
    for indices, w in weights.items():
        points = tuple(PTS[i] for i in indices)
        pairs = set(combinations(points, 2))
        complement = {p: tuple(sorted((Counter(points) - Counter(p)).elements()))
                      for p in pairs}
        splits[w] = [((p, q), (complement[p], complement[q])) for p, q in product(pairs, repeat=2)]

    def value(a, b):
        return sum(w * sum(a.get(p, 0) * b.get(q, 0) for p, q in terms)
                   for w, terms in splits.items())

    assert all(sum(value(n2, residuals[i]) for i in orbit) == 0 for orbit in linear)
    assert all(sum(value(residuals[i], residuals[j]) for i, j in orbit) == 0
               for orbit in quadratic)
    assert value(n2, n2) == 338
    print("frozen degree-eight dual: direct unweighted checks on all 115 orbit sums "
          "give zero and numerator 338 on N^4", flush=True)


def main():
    group = [t for t in product(range(5), repeat=4)
             if (t[0] * t[3] - t[1] * t[2]) % 5]
    assert len(group) == 480
    labels = [(d, e) for d, e in product(REL, repeat=2)]
    lookup = {x: i for i, x in enumerate(labels)}
    maps = [tuple(lookup[act(d, t), act(e, t)] for d, e in labels) for t in group]
    linear = orbits(set(range(len(labels))), [lambda a, m=m: m[a] for m in maps])
    quadratic = orbits(set(combinations_with_replacement(range(len(labels)), 2)),
                       [lambda ab, m=m: tuple(sorted((m[ab[0]], m[ab[1]])))
                        for m in maps])
    assert sum(map(len, linear)) == 169 and sum(map(len, quadratic)) == 169 * 170 // 2
    print(f"degree-eight GL quotient: {len(linear)} N^2*R orbit sums, "
          f"{len(quadratic)} R*R orbit sums; {len(linear) + len(quadratic)} total", flush=True)
    check_five(linear, quadratic, labels)
    degree_eight(linear, quadratic, labels)
    triples = [abc for abc in combinations_with_replacement(PTS, 3)
               if all(sum(x) % 5 == 0 for x in zip(*abc))]
    assert len(triples) == 117
    fixed_count = 0
    for t in group:
        fixed_rel = sum(act(x, t) == x for x in REL)
        fixed_triples = sum(tuple(sorted(transform(x, t) for x in abc)) == abc
                            for abc in triples)
        fixed_count += (fixed_rel * fixed_triples) ** 2
    assert fixed_count % len(group) == 0
    print(f"degree-ten GL quotient: {fixed_count // len(group)} "
          "generator–multiplier orbit sums before discarding dependencies")


if __name__ == "__main__":
    main()

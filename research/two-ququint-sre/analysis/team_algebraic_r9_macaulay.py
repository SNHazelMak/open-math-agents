"""Exact Macaulay tests; run py -m analysis.team_algebraic_r9_macaulay."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial, prod

from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

from .team_algebraic_r8_exact import PTS, add, move


REL = [d for d in PTS if d <= add((0, 0), d, -1)]
POWERS = ((1, 0), (0, 1), (-1, -1))


def add_coeff(row, key, coefficient):
    new = row.get(key, 0) + coefficient
    if new:
        row[key] = new
    elif key in row:
        del row[key]


def norm_power(pts, degree):
    row = Counter()
    for indices in product(pts, repeat=degree):
        key = tuple(sorted(indices))
        row[key, key] += 1
    return dict(row)


def gram(d, e, n2):
    row = {}
    for s in PTS:
        a = tuple(sorted((add(s, d), add(s, d, -1))))
        b = tuple(sorted((add(s, e), add(s, e, -1))))
        add_coeff(row, (a, b), 26)
    if d == e:
        for key, value in n2.items():
            add_coeff(row, key, -(1 + (d == (0, 0))) * value)
    return row


def append_pair(key, i, j):
    a, b = key
    return tuple(sorted((*a, i))), tuple(sorted((*b, j)))


def moment(key):
    a, b = key
    return prod(factorial(k) for k in Counter(a).values()) if a == b else 0


def unrestricted(n2):
    # Numerator of the sphere Haar functional, denominator 25*26*27.
    n3 = norm_power(PTS, 3)
    assert sum(c * moment(k) for k, c in n3.items()) == 25 * 26 * 27
    checked = 0
    for d, e in product(REL, repeat=2):
        row = gram(d, e, n2)
        for i, j in product(PTS, repeat=2):
            assert sum(c * moment(append_pair(k, i, j)) for k, c in row.items()) == 0
            checked += 1
    print(f"unrestricted: exact integer dual annihilates all {checked} rows; "
          "target numerator = 17550", flush=True)


def linear_map(x, y):
    # y is the image of (1,0); move(y) must be the image of (0,1).
    return tuple((x[0] * a + x[1] * b) % 5 for a, b in zip(y, move(y)))


def cyclic_generator():
    origin, base = (0, 0), (1, 0)
    for y in PTS[1:]:
        orbit = [base]
        for _ in range(23):
            orbit.append(linear_map(orbit[-1], y))
        if set(orbit) == set(PTS) - {origin}:
            assert linear_map(orbit[-1], y) == base
            assert all(linear_map(move(x), y) == move(linear_map(x, y)) for x in PTS)
            k = orbit.index(move(base))
            assert k in (8, 16)
            assert all(orbit[(j + k) % 24] == move(x) for j, x in enumerate(orbit))
            q = lambda x: (x[0] ** 2 - x[0] * x[1] + x[1] ** 2) % 5
            assert all(q(move(x)) == q(x) for x in PTS)
            assert all(q(linear_map(x, y)) == q(y) * q(x) % 5 for x in PTS)
            return orbit, pow(k // 8, -1, 3), q
    raise AssertionError("no cyclic generator")


def slice_projection(nontrivial):
    orbit, phase8, q = cyclic_generator()
    phase8 *= nontrivial
    coordinates = {x: (j % 8, (j // 8) * phase8) for j, x in enumerate(orbit)}
    if not nontrivial:
        coordinates[0, 0] = (8, 0)
    charges = [q(x) for x in orbit[:8]] + [0]

    @lru_cache(maxsize=None)
    def canonical(a, b):
        if (sum(charges[x] for x in a) - sum(charges[x] for x in b)) % 5:
            return None
        orbit = {}
        for step in range(8):
            x = tuple(sorted((i + step) % 8 if i < 8 else i for i in a))
            y = tuple(sorted((i + step) % 8 if i < 8 else i for i in b))
            exponent = phase8 * (sum(i < 8 and i + step >= 8 for i in a) -
                                 sum(i < 8 and i + step >= 8 for i in b)) % 3
            if (x, y) in orbit and orbit[x, y] != exponent:
                return None
            orbit[x, y] = exponent
        key = min(orbit)
        return key, orbit[key]

    def project(key, coefficient, output):
        a, b = key
        if any(x not in coordinates for x in (*a, *b)):
            return
        a, b = [tuple(sorted(coordinates[x] for x in side)) for side in (a, b)]
        result = canonical(tuple(i for i, _ in a), tuple(i for i, _ in b))
        if result is None:
            return
        key, phase = result
        phase += sum(j for _, j in a) - sum(j for _, j in b)
        for j, value in enumerate(POWERS[phase % 3]):
            if value:
                add_coeff(output, (*key, j), coefficient * value)

    return project


def modular_rank(rows, p):
    pivots = {}
    for row in rows:
        row = {i: c % p for i, c in row.items() if c % p}
        while row:
            key = min(row)
            if key not in pivots:
                inv = pow(row[key], -1, p)
                pivots[key] = {i: c * inv % p for i, c in row.items()}
                break
            factor = row[key]
            for i, c in pivots[key].items():
                new = (row.get(i, 0) - factor * c) % p
                if new:
                    row[i] = new
                else:
                    row.pop(i, None)
    return len(pivots)


def slice_screen(n2, nontrivial):
    project = slice_projection(nontrivial)
    raw = set()
    for d, e in product(REL, repeat=2):
        row = gram(d, e, n2)
        for i, j in product(PTS, repeat=2):
            projected = {}
            for key, value in row.items():
                project(append_pair(key, i, j), value, projected)
            if projected:
                raw.add(tuple(sorted(projected.items())))
    target = {}
    for key, value in norm_power(PTS, 3).items():
        project(key, value, target)
    if nontrivial:
        # Include all zeta multiples, so the QQ span is the full QQ(zeta) span.
        for row in sorted(raw):
            multiple = {}
            for (*key, component), value in row:
                add_coeff(multiple, (*key, 1), value)
                if component:
                    add_coeff(multiple, (*key, 1), -2 * value)
                    add_coeff(multiple, (*key, 0), -value)
            raw.add(tuple(sorted(multiple.items())))

    columns = sorted(target.keys() | {key for row in raw for key, _ in row})
    index = {key: i for i, key in enumerate(columns)}
    rows = [{index[key]: value for key, value in row} for row in sorted(raw)]
    rhs = {index[key]: value for key, value in target.items()}
    assert rhs
    ranks = [(p, modular_rank(rows, p), modular_rank([*rows, rhs], p))
             for p in (1009, 1013)]
    print(f"slice {'nontrivial' if nontrivial else 'trivial'}: "
          f"{len(rows)} projected distinct rows, {len(columns)} occurring QQ columns,"
          f" modular (prime, rank, augmented rank) = {ranks}", flush=True)

    # A witness solves r.f=0 for all coefficient rows and target.f=1.
    width = len(columns)
    system = DomainMatrix(dict(enumerate([*rows, rhs | {width: 1}])),
                          (len(rows) + 1, width + 1), ZZ)
    reduced, denominator, pivots = system.rref_den()
    if width in pivots:
        print(f"  exact rank {len(pivots)-1}; no dual (target in slice span)", flush=True)
        return
    sparse = reduced.to_dok()
    dual = {p: int(sparse.get((k, width), 0)) for k, p in enumerate(pivots)}
    assert all(sum(value * dual.get(j, 0) for j, value in r.items()) == 0
               for r in rows)
    assert sum(value * dual.get(j, 0) for j, value in rhs.items()) == denominator != 0
    print(f"  exact rank {len(pivots)-1}; rational dual verified on all rows "
          f"({sum(v != 0 for v in dual.values())} nonzero entries)", flush=True)


if __name__ == "__main__":
    n2 = norm_power(PTS, 2)
    unrestricted(n2)
    slice_screen(n2, False)
    slice_screen(n2, True)

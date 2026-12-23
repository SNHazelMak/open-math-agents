"""Direct normalized bar-complex test of Lp5b §1 (Python 3, no GAP)."""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import factorial
import os
import random


def vec(values):
    a = b = 0
    for i, c in enumerate(values):
        if c % p == 1:
            a |= 1 << i
        elif c % p == 2:
            b |= 1 << i
    return a, b


def plus(x, y):
    a, b = x
    c, d = y
    if p == 2:
        return a ^ c, 0
    # Bitplanes of +1 and -1, respectively.
    single = (a | b) ^ (c | d)
    return ((a | c) & single) | (b & d), ((b | d) & single) | (a & c)


def neg(x):
    return x if p == 2 else x[::-1]


def entries(x):
    for sign, bits in zip((1, -1), x):
        while bits:
            bit = bits & -bits
            yield bit.bit_length() - 1, sign
            bits ^= bit


zero = (0, 0)


def echelon(columns, kernel=False):
    basis = {}
    relations = []
    for i, v in enumerate(columns):
        w = (1 << i, 0) if kernel else zero
        while v != zero:
            pivot = (v[0] | v[1]).bit_length() - 1
            if v[1] >> pivot:
                v, w = neg(v), neg(w)
            if pivot not in basis:
                basis[pivot] = v, w
                break
            a, b = basis[pivot]
            v = plus(v, neg(a))
            if kernel:
                w = plus(w, neg(b))
        else:
            if kernel:
                relations.append(w)
    return {i: v for i, (v, _) in basis.items()}, relations


def residue(v, basis):
    for i in sorted(basis, reverse=True):
        if (v[0] >> i) & 1:
            v = plus(v, neg(basis[i]))
        elif (v[1] >> i) & 1:
            v = plus(v, basis[i])
    return v


def rank(columns):
    return len(echelon(columns)[0])


def identity(n):
    return tuple(tuple(int(i == j) for i in range(n)) for j in range(n))


def times(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) % p for col in zip(*b))
                 for row in a)


def power(a, e):
    b = identity(len(a))
    for _ in range(e):
        b = times(a, b)
    return b


def bar(table, action, degree):
    """Columns of normalized differential in degree 0, 1 or 2."""
    q, n = len(table), len(action[0])
    nonid = range(1, q)
    columns = [zero] * (n * (q-1)**degree)

    def put(arg, row, matrix, sign):
        if 0 in arg:
            return
        index = 0
        for g in arg:
            index = (q-1)*index + g-1
        for i in range(n):
            k = index*n+i
            a, b = vec(sign*r[i] for r in matrix)
            columns[k] = plus(columns[k], (a << row, b << row))

    for i, args in enumerate(product(nonid, repeat=degree+1)):
        put(args[1:], i*n, action[args[0]], 1)
        for j in range(degree):
            mid = table[args[j]][args[j+1]]
            put(args[:j]+(mid,)+args[j+2:], i*n, action[0], (-1)**(j+1))
        put(args[:-1], i*n, action[0], (-1)**(degree+1))
    return columns


def linear_combination(coefs, columns):
    out = zero
    for i, s in entries(coefs):
        out = plus(out, columns[i] if s == 1 else neg(columns[i]))
    return out


def tensor(beta, s, n):
    a = b = 0
    for i, sign in entries(beta):
        x, y = s if sign == 1 else neg(s)
        a |= x << (i*n)
        b |= y << (i*n)
    return a, b


def scalar_classes(table, subgroups, expected):
    q = len(table)
    trivial = [identity(1)] * q
    d1 = bar(table, trivial, 1)
    d2 = bar(table, trivial, 2)
    assert all(linear_combination(x, d2) == zero for x in d1)
    boundaries = echelon(d1)[0]
    cycles = echelon(d2, True)[1]
    basis = list(echelon(residue(x, boundaries) for x in cycles)[0].values())
    assert len(basis) == expected
    tests = []
    for group in subgroups:
        subtable = [[group.index(table[x][y]) for y in group] for x in group]
        bd = echelon(bar(subtable, [identity(1)] * p, 1))[0]
        indices = [(x-1)*(q-1)+y-1 for x in group[1:] for y in group[1:]]
        tests.append((indices, bd))
    classes = []
    for coeffs in product(range(p), repeat=len(basis)):
        beta = linear_combination(vec(coeffs), basis)
        assert linear_combination(beta, d2) == zero
        values = dict(entries(beta))
        split = [i for i, (indices, bd) in enumerate(tests)
                 if residue(vec(values.get(j, 0) for j in indices), bd) == zero]
        classes.append((vec(coeffs), split))
    return basis, classes


def check(action, weight, stats):
    n = len(action[0])
    nontrivial = any(a != action[0] for a in action)
    stats['modules'] += weight
    stats['nontrivial'] += nontrivial * weight
    d0, d1 = bar(table, action, 0), bar(table, action, 1)
    assert all(linear_combination(x, d1) == zero for x in d0)
    fixed = echelon(d0, True)[1]
    bd = echelon(d1)[0]
    h = len(d1) - len(bd) - (n-len(fixed))
    assert h >= 0
    lifts = [[residue(tensor(beta, s, n), bd) for beta in basis] for s in fixed]
    free = []
    for group in lines:
        x = action[group[1]]
        diff = [vec(a-b for a, b in zip(col, unit)) for col, unit in zip(zip(*x), action[0])]
        free.append((n-rank(diff))*p == n)
    checked_j = False
    for coeffs, split in classes:
        u = rank(linear_combination(coeffs, lift) for lift in lifts)
        stats['pairs'] += weight
        assert u <= h
        if u == h:
            if not checked_j:
                d2 = bar(table, action, 2)
                assert all(linear_combination(x, d2) == zero for x in d1)
                assert len(d2)-rank(d2)-len(bd) == h
                checked_j = True
            stats['equal'] += weight
            stats['positive_h'] += weight * (h > 0)
            stats['split'] += weight * len(split)
            stats['split_h_pos'] += weight * len(split) * (h > 0)
            assert all(free[i] for i in split), (action, coeffs, split, free)
            stats['nonsplit_nonfree'] += weight * sum(not b for b in free)
        else:
            stats['offeq_split_nonfree'] += weight * sum(not free[i] for i in split)


def unitriangular(n):
    places = [(i, j) for i in range(n) for j in range(i+1, n)]
    for vals in product(range(p), repeat=len(places)):
        a = [list(row) for row in identity(n)]
        for (i, j), v in zip(places, vals):
            a[i][j] = v
        a = tuple(map(tuple, a))
        if power(a, p) == identity(n):
            yield a


def elementary(n, count):
    candidates = list(unitriangular(n))
    if count is None:
        tuples = combinations_with_replacement(candidates, d)
    else:
        tuples = (rng.choices(candidates, k=d) for _ in iter(int, 1))
    seen = set()
    for gens in tuples:
        if any(times(x, y) != times(y, x) for i, x in enumerate(gens) for y in gens[:i]):
            continue
        if count:
            key = tuple(gens)
            if key in seen:
                continue
            seen.add(key)
        weight = factorial(d)
        for t in Counter(gens).values():
            weight //= factorial(t)
        action = []
        for v in elts:
            a = identity(n)
            for g, e in zip(gens, v):
                a = times(a, power(g, e))
            action.append(a)
        yield action, (1 if count else weight)
        if count and len(seen) == count:
            break


def permutation(group):
    cosets = []
    for row in table:
        coset = frozenset(row[g] for g in group)
        if coset not in cosets:
            cosets.append(coset)
    return [tuple(zip(*(identity(len(cosets))[cosets.index(frozenset(row[h] for h in c))]
                       for c in cosets))) for row in table]


def direct(a, b):
    return [tuple(row+(0,)*len(y) for row in x)+tuple((0,)*len(x)+row for row in y)
            for x, y in zip(a, b)]


def controls():
    regular = permutation([0])
    yield regular, 1
    induced = [permutation(line) for line in lines]
    for a in induced:
        yield a, 1
        yield direct(a, regular), 1
        yield direct(a, a), 1
    for a, b in zip(induced, induced[1:]):
        yield direct(a, b), 1


def run(label, modules):
    stats = Counter()
    for action, weight in modules:
        assert all(times(x, y) == action[table[i][j]] for i, x in enumerate(action)
                   for j, y in enumerate(action))
        check(action, weight, stats)
    print(label, dict(stats), flush=True)
    if label == 'controls':
        assert stats['split_h_pos'] and stats['nonsplit_nonfree']


if __name__ == '__main__':
    print('pid', os.getpid(), 'seed', 27861, flush=True)
    rng = random.Random(27861)
    for p, d, name, scalar_h2 in [(2, 3, 'E8', 6), (3, 2, 'E9', 3), (2, 0, 'D8', 3)]:
        if d:
            elts = list(product(range(p), repeat=d))
            table = [[elts.index(tuple((i+j) % p for i, j in zip(x, y))) for y in elts]
                     for x in elts]
        else:
            elts = list(product(range(4), range(2)))
            table = [[elts.index(((a+(-1)**b*c) % 4, (b+f) % 2)) for c, f in elts]
                     for a, b in elts]
        lines = [[0]+sorted({i, table[i][i]}-{0}) for i in range(1, len(elts))]
        lines = [g for i, g in enumerate(lines) if len(g) == p and g not in lines[:i]]
        basis, classes = scalar_classes(table, lines, scalar_h2)
        print(name, 'lines', len(lines), 'scalar classes', len(classes), flush=True)
        run('controls', controls())
        if d:
            for n in range(1, 9-p):
                count = None if n <= 6-p else 250
                run(f'n={n} {"sample" if count else "full"}', elementary(n, count))
    print('PASS')

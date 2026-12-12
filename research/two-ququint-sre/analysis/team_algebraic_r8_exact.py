"""Exact involution eliminants and quartic-span screen for a fixed-free Clifford."""

from itertools import product
from math import prod

from sympy import QQ, I, sqrt
from sympy.polys.matrices import DomainMatrix


def involution_eliminants():
    for d in (5, 25):
        m = (d * d - 1) // 2
        for parity in (1, -1):
            target = parity * d - 1
            # Evaluate the eliminant in Y = (sum of nonidentity c's)^2.
            factors = [26 * target**2 - 4 * k**2 for k in range(m % 2, m + 1, 2)]
            remainder = prod(factors)
            assert remainder != 0
            print(f"parity d={d:2} sign={parity:+}: degree {len(factors)}, "
                  f"nonzero remainder (minimum absolute factor {min(map(abs, factors))})")


PTS = list(product(range(5), repeat=2))


def move(x):
    a, b = x
    return (-b % 5, (a - b) % 5)


def add(x, y, sign=1):
    return tuple((a + sign * b) % 5 for a, b in zip(x, y))


def span_screen(nontrivial):
    field = QQ.algebraic_field((I * sqrt(3) - 1) / 2) if nontrivial else QQ
    root = field.from_sympy((I * sqrt(3) - 1) / 2) if nontrivial else field.one
    orbits = {}
    labels = 0
    for x in PTS:
        if x in orbits or (nontrivial and x == (0, 0)):
            continue
        for j in range(3 if x != (0, 0) else 1):
            orbits[x] = labels, j
            x = move(x)
        labels += 1

    def monomial(x, y, z, w):
        if not all(p in orbits for p in (x, y, z, w)):
            return None
        (a, i), (b, j), (c, k), (d, l) = (orbits[p] for p in (x, y, z, w))
        return (*sorted((a, b)), *sorted((c, d))), root ** ((i + j - k - l) % 3)

    def collect(terms):
        row = {}
        for term in terms:
            item = monomial(*term)
            if item is not None:
                key, value = item
                row[key] = row.get(key, field.zero) + value
        return {key: value for key, value in row.items() if value}

    rel = [x for x in PTS if x <= add((0, 0), x, -1)]
    assert len(rel) == 13
    rows = [collect((add(s, d), add(s, d, -1), add(s, e), add(s, e, -1))
                    for s in PTS) for d, e in product(rel, repeat=2)]
    rhs = [field.convert(2 if d == (0, 0) else 1) / field.convert(26)
           if d == e else field.zero for d, e in product(rel, repeat=2)]
    rows.append(collect((x, y, x, y) for x, y in product(PTS, repeat=2)))
    rhs.append(field.one)
    columns = sorted(set().union(*rows))
    index = {key: j for j, key in enumerate(columns)}
    sparse_rows = {i: {index[key]: value for key, value in row.items()}
                   for i, row in enumerate(rows)}
    for i, value in enumerate(rhs):
        if value:
            sparse_rows[i][len(columns)] = value
    matrix = DomainMatrix(sparse_rows, (len(rows), len(columns) + 1), field)
    reduced, pivots = matrix.rref()
    assert len(columns) not in pivots
    witness = {p: reduced.rep.get(i, {}).get(len(columns), field.zero)
               for i, p in enumerate(pivots)}
    for row, value in zip(rows, rhs):
        assert sum((v * witness.get(index[key], field.zero)
                    for key, v in row.items()), field.zero) == value
    print(f"order-3 permutation eigenmode {'nontrivial' if nontrivial else 'trivial'}: "
          f"{labels} complex amplitudes, {len(rows)} rows, "
          f"{len(columns)} occurring quartic monomials, exact rank {len(pivots)}; "
          "linearized system consistent (verified substitution)")


if __name__ == "__main__":
    involution_eliminants()
    span_screen(False)
    span_screen(True)

"""Exact Burnside dimensions for the degree-fourteen Macaulay system."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb

from .team_algebraic_r10_screen import LABELS, PTS, REPS, STAB, LIN, TRANS, moments, act


def cycles(perm):
    seen = set()
    for i in range(25):
        if i in seen:
            continue
        cy = []
        while i not in seen:
            seen.add(i)
            cy.append(i)
            i = perm[i]
        yield cy


def add(a, b):
    return tuple((x + y) % 5 for x, y in zip(a, b))


def sub(a, b):
    return tuple((x - y) % 5 for x, y in zip(a, b))


def fixed_hist(cycle_list, degrees):
    zero = (0, 0, 0, 0, 0)
    maximum = max(degrees)
    hist = [Counter({zero: 1})] + [Counter() for _ in range(maximum)]
    for cyc in cycle_list:
        k = len(cyc)
        c = moments(cyc)
        for j in range(k, maximum + 1):
            for a, v in hist[j - k].items():
                hist[j][add(a, c)] += v
    return [hist[j] for j in degrees]


def compatible(hist, delta):
    return sum(n * hist.get(sub(a, delta), 0) for a, n in hist.items())


def quotient(total, order):
    q, r = divmod(total, order)
    assert r == 0
    return q


def move_moments(g, t, k, v):
    a, b, c, d = g
    r, s = t
    x, y, xx, xy, yy = v
    ax, ay = a*x+b*y, c*x+d*y
    return tuple(z % 5 for z in (
        ax+k*r, ay+k*s,
        a*a*xx+2*a*b*xy+b*b*yy+2*r*ax+k*r*r,
        a*c*xx+(a*d+b*c)*xy+b*d*yy+r*ay+s*ax+k*r*s,
        c*c*xx+2*c*d*xy+d*d*yy+2*s*ay+k*s*s,
    ))


def count_transpose(columns, rows):
    zero = (0,)*5
    totals = [0, 0]
    rel_delta = {rep: sub(moments((PTS.index(rep[1]),)*2),
                          moments((PTS.index(rep[0]),)*2)) for rep in LABELS}
    rel_delta = {rep: (0, 0, *v[2:]) for rep, v in rel_delta.items()}

    @lru_cache(maxsize=250)
    def square_hist(square):
        return fixed_hist(cycles(square), (5, 7))

    for g, p in LIN.items():
        swaps = Counter(rel_delta[(d, e)] for d, e in LABELS
                        if act(d, g) == e and act(e, g) == d)
        for t, shift in zip(TRANS, PTS):
            perm = tuple(t[x] for x in p)
            square = tuple(perm[x] for x in perm)
            h5, h7 = square_hist(square)
            totals[0] += sum(n*swaps.get(sub(v, move_moments(g, shift, 5, v)), 0)
                             for v, n in h5.items())
            totals[1] += sum(n for v, n in h7.items() if v == move_moments(g, shift, 7, v))
    print("including transpose: columns", quotient(columns*12000+totals[0], 24000),
          "rows", quotient(rows*12000+totals[1], 24000), flush=True)


def main():
    zero = (0,)*5
    identity = tuple(range(25))
    assert len(LIN) == 480
    perm_reps = {p: [rep for rep in REPS if p in STAB[rep]] for p in LIN.values()}
    deltas = {rep: sub(moments((PTS.index(rep[1]),)*2),
                       moments((PTS.index(rep[0]),)*2)) for rep in REPS}
    # The first two coordinates of the pair-charge difference are zero.
    deltas = {rep: (0, 0, *v[2:]) for rep, v in deltas.items()}
    raw5, raw7 = fixed_hist(cycles(identity), (5, 7))
    assert sum(raw5.values()) == comb(29, 5)
    assert sum(raw7.values()) == comb(31, 7)
    sums5 = Counter()
    for a, n in raw5.items():
        sums5[a[:2]] += n
    linear_pair_count = sum(n*n for n in sums5.values())
    # Every nonidentity translation consists of five cycles of length five.
    # Each cycle is an affine line and its moments up to degree two vanish.
    assert all(len(cyc) == 5 and moments(cyc) == zero
               for t in TRANS[1:] for cyc in cycles(t))
    print("Weyl-only compatible pairs before translations:", linear_pair_count, flush=True)
    print("Weyl-only multiplier orbits:", quotient(linear_pair_count + 24*25, 25), flush=True)
    totals_cols = Counter()
    col_layers = Counter()
    totals_rows = Counter()
    seen = set()
    for p, t in product(LIN.values(), TRANS):
        perm = tuple(t[x] for x in p)
        seen.add(perm)
        hist = fixed_hist(cycles(perm), range(8))
        h5 = hist[5]
        singles = [sum(h.values()) for h in hist]
        disjoint = []
        for k, h in enumerate(hist):
            remainder = compatible(h, zero) - sum(disjoint[j]*singles[k-j] for j in range(k))
            assert remainder >= 0
            disjoint.append(remainder)
            totals_rows[k] += remainder*singles[7-k]
        for rep in perm_reps[p]:
            totals_cols[rep] += compatible(h5, deltas[rep])
            residual_layers = []
            for k in range(6):
                remainder = compatible(hist[k], deltas[rep]) - sum(
                    residual_layers[j]*singles[k-j] for j in range(k))
                assert remainder >= 0
                residual_layers.append(remainder)
                col_layers[rep, k] += remainder*singles[5-k]
    assert len(seen) == 12000
    columns = {rep: quotient(totals_cols[rep], 25*len(STAB[rep])) for rep in REPS}
    print("Weyl, quadratic and GL candidate columns by residual representative:", columns, flush=True)
    print("total columns before dependencies:", sum(columns.values()), flush=True)
    col_layers = {k: sum(quotient(col_layers[rep, k], 25*len(STAB[rep])) for rep in REPS)
                  for k in range(6)}
    assert sum(columns.values()) == sum(col_layers.values())
    print("columns by unmatched multiplier degree:", col_layers, flush=True)
    rows = {k: quotient(n, len(seen)) for k, n in totals_rows.items()}
    print("total rows:", sum(rows.values()), flush=True)
    print("rows by unmatched degree:", rows, flush=True)
    count_transpose(sum(columns.values()), sum(rows.values()))


if __name__ == "__main__":
    main()

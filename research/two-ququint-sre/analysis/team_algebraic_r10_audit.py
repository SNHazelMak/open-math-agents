"""Check sampled inverse coefficient rows against forward orbit products."""

from collections import Counter
from itertools import islice, product
from random import Random

from .team_algebraic_r10_screen import (
    GL, LIN, PTS, TRANS, act, col, coefficient_row, encode, matched_rows, permute,
    offdiagonal_rows,
)


def diff(xs, ys):
    result = Counter(xs)
    result.subtract(ys)
    if any(v < 0 for v in result.values()):
        return None
    return tuple(sorted(result.elements()))


def shift(x, d, sign):
    return encode(((x[0] + sign*d[0]) % 5, (x[1] + sign*d[1]) % 5))


def forward(key, monomial):
    (d, e), a, b = key
    orbit = set()
    for g in GL:
        f, h = act(d, g), act(e, g)
        c, z = permute(a, LIN[g]), permute(b, LIN[g])
        orbit.update((f, h, permute(c, t), permute(z, t)) for t in TRANS)
    gram = {(f, h): {
        (tuple(sorted((shift(s, f, 1), shift(s, f, -1)))),
         tuple(sorted((shift(s, h, 1), shift(s, h, -1))))) for s in PTS
    } for f, h in {(g[0], g[1]) for g in orbit}}
    coefficient = 0
    for f, h, u, v in orbit:
        q, r = diff(monomial[0], u), diff(monomial[1], v)
        coefficient += 26*((q, r) in gram[f, h])
        if f == h and q is not None and q == r:
            coefficient -= (1 + (f == (0, 0))) * (1 + (q[0] != q[1]))
    return coefficient


def main():
    rng = Random(104)
    a = (0, 1, 2, 3, 4)
    translations = {(permute(a, t), permute(a, t)) for t in TRANS}
    assert len(translations) == 5
    key = col((0, 0), (0, 0), a, a)
    assert all(col((0, 0), (0, 0), u, v) == key for u, v in translations)
    s = tuple(sorted(a + (0, 0)))
    assert coefficient_row(s, s)[key] == forward(key, (s, s))
    print("verified a non-free translation orbit and its coefficient", flush=True)
    ms = rng.sample(sorted(matched_rows()), 8)
    ms += rng.sample(list(islice(offdiagonal_rows(3), 400)), 8)
    count = 0
    for m in ms:
        row = coefficient_row(*m)
        for k in rng.sample(sorted(row), min(5, len(row))):
            direct = forward(k, m)
            assert row[k] == direct, (m, k, row[k], direct)
            count += 1
    print(f"verified {count} exact forward-vs-inverse orbit coefficients", flush=True)


if __name__ == "__main__":
    main()

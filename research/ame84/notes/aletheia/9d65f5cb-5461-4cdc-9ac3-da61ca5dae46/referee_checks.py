"""Independent exact checks using the archived labels, means and corrections."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from math import comb, prod
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "a777450f-008e-4a32-9cbb-76330ceb9589"))
import review_checks as old

G = (4,) * 8
ZERO = (0,) * 8


def xor(u, v):
    return tuple(a ^ b for a, b in zip(u, v, strict=True))


def turn_site(i, k):
    return i - i % 4 + (i + k) % 4


def turn(u, k):
    return tuple(u[turn_site(i, -k)] for i in range(8))


def sign(u, k):
    return (-1) ** sum((v[0] ^ v[4]) & 1 for v in (turn(u, j) for j in range(1, k + 1)))


def support(u):
    return frozenset(i for i, a in enumerate(u) if a)


def inside_h(u):
    delta = u[0] ^ u[2]
    return delta in (0, 4) and all(u[i] ^ u[j] == delta for i, j in old.PAIRS)


def phase(u, v):
    return old.pauli_phase(u, v)


def real_phase(u, v):
    return (1, 0, -1, 0)[phase(u, v)]


def related_legs(w, side, shift, translate):
    """Propagate constraints on the cycle edges, starting outside the cut."""
    todo = set(range(8))
    components = []
    while todo:
        start = next(iter(todo - side), min(todo))
        choices = range(16) if start in side else (0,)
        images = []
        for value in choices:
            i, cur = start, value
            track = {}
            while i not in track:
                track[i] = cur
                i = turn_site(i, shift)
                cur ^= w[i] ^ translate
            if cur == value and all(not cur or i in side for i, cur in track.items()):
                images.append(track)
        todo.difference_update(track)
        components.append(images)
    for cs in product(*components):
        u = {i: d for c in cs for i, d in c.items()}
        yield tuple(u[i] for i in range(8))


def higher_probe(w, mean, diagonal, corrections):
    side = support(w)
    total = sum(real_phase(u, xor(u, w)) * m * mean.get(xor(u, w), 0)
                for u, m in mean.items() if support(u) <= side)
    related = {}
    for k, g in product(range(4), (0, 4)):
        for u in related_legs(w, side, k, g):
            v = xor(u, w)
            if not diagonal(u) or support(v) - side:
                continue
            uv = turn(u, k)
            assert xor(uv, (g,) * 8) == v
            s = sign(u, k) * (real_phase(uv, G) if g else 1)
            assert abs(s) == 1 and related.setdefault(u, s) == s
    total += sum(real_phase(u, xor(u, w)) *
                 (s * diagonal(u) - mean.get(u, 0) * mean.get(xor(u, w), 0))
                 for u, s in related.items())

    # Enumerate physical output pairs by their supports first. Recover the
    # stored correction by inverse rotation instead of solving per scale.
    used = {}
    for five, scales in corrections.items():
        for j, k in product(range(4), repeat=2):
            left = frozenset(turn_site(i, j) for i in five)
            right = frozenset(turn_site(i, k) for i in five)
            if left | right != side:
                continue
            overlap = sorted(left & right)
            choices = [tuple(d for d in range(1, 16) if d != 4 and d ^ w[i] not in (0, 4))
                       for i in overlap]
            base = [w[i] if i in left - right else 0 for i in range(8)]
            if any(w[i] == 4 for i in left ^ right):
                continue
            for ds in product(*choices):
                for i, d in zip(overlap, ds, strict=True):
                    base[i] = d
                u = tuple(base)
                v = xor(u, w)
                x, y = turn(u, -j), turn(v, -k)
                h = scales.get(xor(x, y), 0)
                if not h or inside_h(x) or inside_h(y):
                    continue
                coef = real_phase(x, y) * real_phase(u, v) * sign(x, j) * sign(y, k)
                change = coef * h * min(diagonal(x), diagonal(y))
                if change:
                    assert (u, v) not in used
                    used[u, v] = change
    value = total + sum(used.values()) - 4**(2 * len(side) - 8) * mean[w]
    print(f"{len(side)}-site direct probe: {len(used)} ordered edges; residual {value}")
    return len(used), value


def controls():
    def bracket(a, b):
        return ((a & (b >> 2)) ^ (b & (a >> 2))) & 3

    def twisted_character(a, b):
        return (-1) ** (bracket(a, b).bit_count() + ((b & (b >> 2)) & 3).bit_count())

    def conv(f, g):
        h = [0] * (len(f) + len(g) - 1)
        for i, a in enumerate(f):
            for j, b in enumerate(g):
                h[i+j] += a*b
        return h

    local = [sum(twisted_character(a, b) for b in range(1, 16)) for a in range(16)]
    assert local == [3 if a == 0 else (4 * twisted_character(0, a) - 1) for a in range(16)]
    aw = (1, 0, 0, 0, 0, 840, 4620, 21000, 39075)
    for q in range(9):
        poly = [1]
        for s in [-5] * q + [3] * (8-q):
            poly = conv(poly, [1, s])
        b = sum(Q(x*y, comb(8, k)*15**k) for k, (x, y) in enumerate(zip(aw, poly))) / 65536
        assert b >= 0 and (not q % 2 or not b)
    print("Independent all-replica swap/positivity test: ququart diagonal control passes.")

    # Check the bijection of eligible cube entries on a fixed qubit five-set.
    words = list(product(range(1, 4), repeat=5))
    wt = lambda v: sum(bool(x) for x in v)
    commute = lambda u, v: sum(a and b and a != b for a, b in zip(u, v)) % 2 == 0
    target = {u for u in product(range(4), repeat=5) if wt(u) == 4}
    first = {(u, xor(u, v)) for u, v in product(words, repeat=2)
             if commute(u, v) and wt(xor(u, v)) == 4}
    second = {(u, v) for u, v in product(words, target)
              if commute(u, v) and wt(xor(u, v)) == 5}
    assert first == second
    print(f"Qubit parity pairing: {len(first)} ordered terms per sum before forced zeros.")


def main():
    assert __debug__
    prior = old.PRIOR / "extended_primal.json.gz"
    _, raw, scale, key = old.read_table(prior, nested=True)
    _, m = old.archive()
    mean = {old.word(i): x for i, x in enumerate(m) if x}
    diagonal = lambda w: Q(raw[key(w)], scale)
    corrections = {
        frozenset(map(int, cut)): {
            tuple((int(w) >> (4*i)) & 15 for i in range(8)): Q(h)
            for w, h in table.items()
        }
        for cut, table in json.loads((HERE / "five_scales.json").read_text()).items()
    }
    covered = Counter(frozenset(turn_site(i, j) for i in side)
                      for side in corrections for j in range(4))
    assert len(covered) == 56 and set(covered.values()) == {1}
    assert all(sum(map(abs, table.values())) < 1 for table in corrections.values())
    archive = (HERE / "higher_rows.out").read_text()
    submitted = re.findall(r"ordered corrections (\d+) correction \S+ residual (\S+)", archive)
    assert len(submitted) == 2
    for ident, (count, residual), (lo, hi) in zip(
            (582, 74272), submitted, ((-19, -18), (12, 13)), strict=True):
        actual = higher_probe(old.word(ident), mean, diagonal, corrections)
        assert actual == (int(count), Q(residual)) and lo < actual[1] < hi
    i, j, k = (old.word(x) for x in (8738, 74272, 65538))
    v = {x: diagonal(x) - mean[x]**2 for x in (i, j, k)}
    assert xor(i, j) == k and phase(i, j) == 0
    # Comparisons with rational bounds avoid square roots. These bounds
    # use Cauchy directly, independently of the submitted weight-19 form.
    errors = [Q(1, 420000), Q(1, 600000), Q(1, 9000000)]
    squares = [v[i]*v[j], mean[i]**2*v[j]*v[k], mean[j]**2*v[i]*v[k]]
    assert all(s < e**2 for s, e in zip(squares, errors))
    endpoint = prod(mean[x] for x in (i, j, k)) + sum(errors)
    assert endpoint < 0
    print(f"Signed zero-fill also fails with different Cauchy bounds: upper endpoint {endpoint}.")
    controls()


if __name__ == "__main__":
    main()

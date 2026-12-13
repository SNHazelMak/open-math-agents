"""Independent exact stress checks for L2; Python standard library only."""

from collections import Counter, defaultdict
from itertools import product


def cycles_and_cuts():
    def shift_site(j):
        cycle = (1, 3, 7, 5) if j % 2 else (0, 4, 2, 6)
        return cycle[(cycle.index(j) + 1) % 4]

    def orbit(mask):
        result = set()
        for _ in range(4):
            result.add(mask if mask & 1 else mask ^ 255)
            mask = sum(1 << shift_site(j) for j in range(8) if mask >> j & 1)
        return frozenset(result)

    all_cuts = {mask for mask in range(256) if mask & 1 and mask.bit_count() == 4}
    orbits = {orbit(mask) for mask in all_cuts}
    assert set().union(*orbits) == all_cuts
    assert Counter(map(len, orbits)) == {1: 3, 2: 4, 4: 6}
    reps = "0123 0124 0126 0127 0134 0135 0136 0145 0147 0235 0236 0246 0367"
    rep_masks = {sum(1 << int(j) for j in rep) for rep in reps.split()}
    assert all(len(o & rep_masks) == 1 for o in orbits)
    print("exact: the stated representatives cover all 35 cuts once by orbit")


# Coefficient tuples in Z[z]/(z^4+1), with z = exp(2*pi*i/8).
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)


def phase(v, n):
    result = [0] * 4
    for k, x in enumerate(v):
        j = (k + n) % 8
        result[j % 4] = x if j < 4 else -x
    return tuple(result)


def mul(a, b):
    result = [0] * 4
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            result[(j + k) % 4] += x * y * (1 if j + k < 4 else -1)
    return tuple(result)


def conj(a):
    x, y, z, w = a
    return (x, -w, -z, -y)


def signed_shift(word):
    return (word[-1],) + word[:-1], word[-1] // 2


def half_bases(words):
    bases = [[] for _ in range(8)]
    unseen = set(words)
    while unseen:
        start = word = min(unseen)
        terms, turn = [], 0
        while word in unseen:
            unseen.remove(word)
            terms.append((word, turn))
            word, sign_bit = signed_shift(word)
            turn ^= sign_bit
        assert word == start
        length = len(terms)
        # The coefficients below are those of twice a normalized vector.
        scale = {1: (2, 0, 0, 0), 2: (0, 1, 0, -1), 4: ONE}[length]
        for j in range(8):
            if (j * length - 4 * turn) % 8 == 0:
                bases[j].append([(w, phase(scale, 4 * s - j * k))
                                 for k, (w, s) in enumerate(terms)])
    assert [len(b) for b in bases] == [32] * 8
    return bases


def check_blocks(words):
    bases = half_bases(words)
    for m in range(8):
        matrix = {}
        for j in range(8):
            for left, right in zip(bases[(j + m) % 8], bases[j], strict=True):
                for a, x in left:
                    for b, y in right:
                        v = mul(x, conj(y))
                        matrix[a, b] = tuple(p + q for p, q in
                                             zip(matrix.get((a, b), ZERO), v))
        columns = defaultdict(dict)
        for (a, b), v in matrix.items():
            aa, sa = signed_shift(a)
            bb, sb = signed_shift(b)
            assert phase(v, 4 * (sa ^ sb)) == phase(matrix.get((aa, bb), ZERO), m)
            columns[b][a] = v
        assert set(columns) == set(words)
        gram = defaultdict(lambda: [0] * 4)
        for col in columns.values():
            for a, x in col.items():
                for b, y in col.items():
                    for k, v in enumerate(mul(x, conj(y))):
                        gram[a, b][k] += v
        assert all(g == ([16, 0, 0, 0] if a == b else [0] * 4)
                   for (a, b), g in gram.items())
        assert all((a, a) in gram for a in words)
    print("exact: constructed M=4U with M M^dagger=16I and R M R^T=z^m M for all eight m")


def check_transpose(words):
    # U=I in the +1 sector. P and Q are high-qubit Y on corresponding
    # sites 0 and 1 of cut 0123, respectively.
    y = {((w[0] ^ 2,) + w[1:], w): phase(ONE, 2 + 4 * (w[0] // 2))
         for w in words}
    direct = [0] * 4
    for w in words:
        # Acting on |w,w> flips the same bit on both halves, so the
        # resulting word contributes to the overlap with the diagonal state.
        turn = 2 if w[0] < 2 else -2
        for k, v in enumerate(phase(ONE, 2 * turn)):
            direct[k] += v
    with_t = [sum(mul(v, v)[k] for v in y.values()) for k in range(4)]
    without_t = [sum(mul(v, y[b, a])[k] for (a, b), v in y.items()) for k in range(4)]
    assert direct == with_t == [-256, 0, 0, 0]
    assert without_t == [256, 0, 0, 0]
    print("exact: antisymmetric Pauli example has direct expectation -1, trace/256")
    print("       -1 with the transpose and +1 without it")


if __name__ == "__main__":
    words = list(product(range(4), repeat=4))
    cycles_and_cuts()
    check_blocks(words)
    check_transpose(words)

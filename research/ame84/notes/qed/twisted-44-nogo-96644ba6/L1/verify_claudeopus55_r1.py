"""Independent L1 checks: exact signed word orbits and a replay-basis diagnostic."""

from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] /
                       "aletheia" / "36426e0b-0034-4477-afa5-8711502fdc9b"))
from frame import np, sym

A, B = (0, 4, 2, 6), (1, 3, 7, 5)
WORDS = list(product(range(4), repeat=4))


def r(a):
    return a[-1:] + a[:-1], 4 * (a[-1] // 2)


def t(x):
    x0, x1, x2, x3, x4, x5, x6, x7 = x
    return (x6, x5, x4, x1, x0, x7, x2, x3), 4 * ((x6 // 2) ^ (x5 // 2))


def undo(a, b):
    x = [0] * 8
    for site, digit in zip(A + B, a + b):
        x[site] = digit
    return tuple(x)


def swap_b(x):
    return tuple(digit ^ (2 if i in B else 0) for i, digit in enumerate(x))


def exact_checks():
    seen = set()
    bases = [[] for _ in range(8)]
    orbits = Counter()
    for a in WORDS:
        if a in seen:
            continue
        orbit = {}
        z, phase = a, 0
        while z not in seen:
            seen.add(z)
            orbit[z] = phase
            z, s = r(z)
            phase = (phase + s) % 8
        assert z == a
        n = len(orbit)
        orbits[n, phase] += 1
        for j in range(8):
            if (n * j - phase) % 8 == 0:
                v = {x: (p - k * j) % 8 for k, (x, p) in enumerate(orbit.items())}
                for x, p in v.items():
                    y, s = r(x)
                    assert (p + s - v[y]) % 8 == j
                bases[j].append(v)
    assert [len(basis) for basis in bases] == [32] * 8
    print("exact: R orbit counts (length, holonomy exponent):", sorted(orbits.items()))
    print("exact: all eight R eigenspaces have 32 orbit basis vectors")

    words8 = list(product(range(4), repeat=8))
    markers = dict(zip(words8, range(1, len(words8) + 1)))
    images = {}
    expected = {}
    for x in words8:
        y, p = images[x] = t(x)
        expected[y] = markers[x] * (1 if p == 0 else -1)
        yy, q = t(swap_b(x))
        assert yy == swap_b(y) and (p - q) % 8 == 4
    assert np.array_equal(sym(np.arange(1, len(words8) + 1)),
                          [expected[x] for x in words8])
    for a, b in product(WORDS, repeat=2):
        aa, p = r(a)
        bb, q = r(b)
        assert images[undo(a, b)] == (undo(aa, bb), (p + q) % 8)
    print("exact: factorization, frame.sym convention, and W anticommutation on all words")

    count = Counter()
    for j, k in product(range(8), repeat=2):
        m = (j - k) % 8
        for u, v in product(bases[j], bases[k]):
            # vec(u v^*) has monomial coefficients zeta^(p-q).
            vec = {undo(a, b): (p - q) % 8
                   for (a, p), (b, q) in product(u.items(), v.items())}
            for x, p in vec.items():
                y, s = images[x]
                assert (p + s - vec[y]) % 8 == m
            count[m] += 1
    assert count == dict.fromkeys(range(8), 8192)
    print("exact: T eigenphases on all 65,536 vec(u v^*) basis elements; 8192 per phase")


def numerical_diagnostic():
    indices = {a: i for i, a in enumerate(WORDS)}
    rm = np.zeros((256, 256))
    for a, i in indices.items():
        y, p = r(a)
        rm[indices[y], i] = 1 if p == 0 else -1
    _, u = np.linalg.eig(rm)
    print("numerical: deviation of replay-style eig columns from orthonormality:",
          np.max(np.abs(u.conj().T @ u - np.eye(256))))


if __name__ == "__main__":
    exact_checks()
    numerical_diagnostic()

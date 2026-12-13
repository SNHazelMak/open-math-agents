"""Independent exact finite checks and numerical boundary tests for L4."""

from collections import Counter
from itertools import combinations, product
from math import sqrt

import numpy as np


A, B = (0, 4, 2, 6), (1, 3, 7, 5)
PI = (4, 3, 6, 7, 2, 1, 0, 5)
WORDS = list(product(range(4), repeat=4))
INDEX = {w: i for i, w in enumerate(WORDS)}
CUTS = list(combinations(range(8), 4))
PERMS = [c + tuple(s for s in range(8) if s not in c) for c in CUTS]
ROOTS = np.exp(2j * np.pi * np.arange(8) / 8)
I = np.eye(256)


def sign(digit):
    return 1 - 2 * (digit // 2)


def full_step(w):
    v = [0] * 8
    for s, t in enumerate(PI):
        v[t] = w[s]
    return tuple(v), sign(v[0]) * sign(v[1])


def half_step(w):
    v = w[-1:] + w[:-1]
    return v, sign(v[0])


def exact_checks():
    traces = [0] * 8
    for w in WORDS:
        v, p = w, 1
        for k in range(8):
            if v == w:
                traces[k] += p
            v, q = half_step(v)
            p *= q
        assert (v, p) == (w, 1)
    assert traces == [256] + [0] * 7
    print("Exact: signed half-shift traces", traces)

    dest, phase = [], []
    for a, b in product(WORDS, repeat=2):
        w = tuple((a + b)[(A + B).index(s)] for s in range(8))
        v, p = full_step(w)
        ra, pa = half_step(a)
        rb, pb = half_step(b)
        assert tuple(v[s] for s in A) == ra
        assert tuple(v[s] for s in B) == rb and p == pa * pb
        dest.append(INDEX[ra] * 256 + INDEX[rb])
        phase.append(p)
    assert len(set(dest)) == 65536
    print("Exact: T = R tensor R on all 65,536 computational words")

    def rep(c):
        c = set(c)
        return tuple(sorted(c if 0 in c else set(range(8)) - c))

    orbits = {}
    for c in CUTS:
        if 0 in c:
            orbit = {c}
            v = rep(PI[s] for s in c)
            while v not in orbit:
                orbit.add(v)
                v = rep(PI[s] for s in v)
            assert v == c
            orbits[min(orbit)] = len(orbit)
    assert Counter(orbits.values()) == {1: 3, 2: 4, 4: 6}
    assert ["".join(map(str, c)) for c in sorted(orbits)] == [
        "0123", "0124", "0126", "0127", "0134", "0135", "0136",
        "0145", "0147", "0235", "0236", "0246", "0367",
    ]
    print("Exact: all cut-orbit representatives, including 0246")
    return np.array(dest), np.array(phase)


def spectral_bases():
    columns = [[] for _ in range(8)]
    unseen = set(WORDS)
    while unseen:
        w = min(unseen)
        v, phase = w, 0
        indices, powers = [], []
        while v in unseen:
            unseen.remove(v)
            indices.append(INDEX[v])
            powers.append(phase)
            v, p = half_step(v)
            phase += 4 * (p == -1)
        assert v == w
        for j, group in enumerate(columns):
            if (phase - j * len(indices)) % 8 == 0:
                exponents = [(p - j * k) % 8 for k, p in enumerate(powers)]
                for k, i in enumerate(indices):
                    v, p = half_step(WORDS[i])
                    l = (k + 1) % len(indices)
                    assert INDEX[v] == indices[l]
                    assert (exponents[k] + 4 * (p == -1) - exponents[l]) % 8 == j
                group.append((indices, exponents))
    assert [len(group) for group in columns] == [32] * 8
    print("Exact: signed-orbit eigenvector phases and eight multiplicities of 32")

    H = np.zeros((256, 256), complex)
    for j, group in enumerate(columns):
        for k, (indices, exponents) in enumerate(group):
            H[indices, j * 32 + k] = ROOTS[exponents] / sqrt(len(indices))
    assert np.linalg.norm(H.conj().T @ H - I) < 1e-12
    return H


def errors(x):
    tensor = x.reshape((4,) * 8).transpose(np.argsort(A + B))
    result = []
    for p in PERMS:
        m = tensor.transpose(p).reshape(256, 256)
        result.append(16 * np.linalg.norm(m @ m.conj().T - I / 256))
    result = np.array(result)
    assert np.max(np.abs(result - result[::-1])) < 1e-11
    return result


def stress(dest, phase, H):
    for m in range(8):
        # Deliberately ordered so the sector shifts each whole spectral block.
        cols = np.arange(256)
        rows = (cols + 32 * m) % 256
        unitary = H[:, rows] @ H.conj().T
        phi = unitary / 16
        e_phi = errors(phi)
        for rank in (1, 255, 256):
            singular_values = np.zeros(256)
            singular_values[:rank] = 16 / sqrt(rank)
            x = (H[:, rows] * singular_values) @ H.conj().T
            psi = x / 16
            for y in (phi, psi):
                eig = phase * y.ravel() - ROOTS[m] * y.ravel()[dest]
                assert np.linalg.norm(eig) < 1e-12
                assert abs(np.linalg.norm(y) - 1) < 1e-12
            e_psi = errors(psi)
            e_A = e_psi[CUTS.index(tuple(sorted(A)))]
            assert e_phi[CUTS.index(tuple(sorted(A)))] < 1e-12
            assert abs(e_A - sqrt(256 / rank - 1)) < 1e-11
            assert np.linalg.norm(psi - phi) <= e_A + 1e-12
            assert np.max(e_phi - e_psi) <= 32 * e_A + 1e-12
            assert np.max(e_phi) <= 33 * np.max(e_psi) + 1e-12
        print(f"Numerical: zeta^{m}, ranks 1, 255, 256; all 70 oriented cuts pass")


if __name__ == "__main__":
    dest, phase = exact_checks()
    stress(dest, phase, spectral_bases())

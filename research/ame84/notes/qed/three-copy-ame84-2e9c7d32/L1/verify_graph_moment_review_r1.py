"""Review check: replay's graph_moment (Gauss-sum congruence diagonalisation over F_5)
against brute-force tensor contraction for small graph states (n=3, d=5),
all 6^3 letter words, several adjacency matrices (incl. ones forcing the
no-diagonal-pivot branch). Numerical with tolerance 1e-9 on exact values."""

from itertools import product
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import replay_gpt63astra_r1 as rp

PERM = ((0, 1, 2), (2, 0, 1), (1, 2, 0), (1, 0, 2), (2, 1, 0), (0, 2, 1))
d = 5


def perm_matrix(src):
    P = np.zeros((d**3, d**3))
    for i in product(range(d), repeat=3):
        out = tuple(i[src[t]] for t in range(3))
        P[np.ravel_multi_index(out, (d,) * 3), np.ravel_multi_index(i, (d,) * 3)] = 1
    return P


def graph_state(G):
    n = len(G)
    zeta = np.exp(2j * np.pi / d)
    psi = np.zeros((d,) * n, dtype=complex)
    for x in product(range(d), repeat=n):
        q = sum(G[i][j] * x[i] * x[j] for i in range(n) for j in range(i + 1, n))
        psi[x] = zeta ** (q % d)
    return psi / np.sqrt(d**n)


def main():
    Ps = [perm_matrix(p) for p in PERM]
    graphs = [
        ((0, 1, 2), (1, 0, 3), (2, 3, 0)),
        ((0, 1, 0), (1, 0, 1), (0, 1, 0)),
        ((0, 4, 4), (4, 0, 0), (4, 0, 0)),
        ((0, 2, 1), (2, 0, 4), (1, 4, 0)),
    ]
    for G in graphs:
        psi = graph_state(G)
        T = np.einsum("abc,def,ghi->adgbehcfi", psi, psi, psi).reshape((d**3,) * 3)
        rp.GRAPH = G
        for word in product(range(6), repeat=3):
            out = T
            for i, w in enumerate(word):
                out = np.moveaxis(np.tensordot(Ps[w], out, axes=([1], [i])), 0, i)
            val = np.vdot(T, out) * d**3
            a, b = rp.graph_moment(tuple(PERM[w] for w in word))
            pred = a + b * np.sqrt(5)
            assert abs(val - pred) < 1e-9, (G, word, val, pred)
        print("graph", G, ": all 216 words match graph_moment")
    print("GRAPH MOMENT CHECK PASS")


if __name__ == "__main__":
    main()

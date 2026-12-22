"""Higher-degree restricted multipliers on unrestricted sector variables.

Prove independence of the scalar generators by a modular Jacobian minor.
"""
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

from collections import Counter
from itertools import combinations, permutations
from math import comb
import numpy as np
import flint

P, I = 65537, 256
assert I*I % P == P-1
R = 8
N = 4096
words = np.arange(65536, dtype=np.int32)
pop = np.array([i.bit_count() for i in range(256)])
cuts = np.flatnonzero(pop == 4)
rng = np.random.default_rng(84311)


def turn(w):
    return ((w & 0x7777) << 1) | ((w & 0x8888) >> 3)


def orbit(w):
    for _ in range(4):
        yield w
        w = turn(w)


def sector():
    address = np.full(65536, -1, dtype=np.int32)
    phase = np.zeros(65536, dtype=np.int32)
    ix = 0
    for w in range(65536):
        o = list(dict.fromkeys(orbit(w)))
        if w != min(o):
            continue
        e, a = 0, []
        for x in o:
            a.append([1, I, -1, -I][e % 4])
            e += 1 + 2*pop[(turn(x) >> 8) & 17]
        if e % 4 == 0:
            address[o], phase[o] = ix, a
            ix += 1
    assert ix == 8192 and np.count_nonzero(address >= 0) == 32640
    labels = np.r_[rng.permutation(ix), N]
    x, y = rng.integers(P, size=(2, ix), dtype=np.int64)
    ket = (phase*x[address]) % P
    bra = (np.where(abs(phase) == I, -phase, phase)*y[address]) % P
    for z, mu in ((ket, -I), (bra, I)):
        assert not np.any(((1-2*(pop[(turn(words) >> 8) & 17] & 1))*z-mu*z[turn(words)]) % P)
    return labels[address], phase, ket.astype(float), bra.astype(float)


addr, phase, X, Y = sector()
rows, kinds = [], []


def add(k, tag, w, g):
    # The derivative in X, pulled back through its sector basis.
    a = np.bincount(addr[w].ravel(), (phase[w]*g).ravel(), minlength=N)
    rows.append((a[:N].astype(np.int64) % P).astype(np.int32))
    kinds.append((k, tag))


def packed(mask):
    pos = [i for i in range(8) if mask >> i & 1]
    return np.array([sum(((v >> i) & 1) << j for i, j in enumerate(pos))
                     for v in range(16)], dtype=np.int32)


def powers(w, tag):
    a, b = X[w], Y[w]
    s = a @ b.T % P
    grad = b
    for k in range(2, R+1):
        grad = s.T @ grad % P
        add(k, tag, w, k*grad)


def generate():
    # All orbit/complement classes of high Fourier characters, including b.
    for mask in range(256):
        if mask == min(min(orbit(mask)), min(orbit(255 ^ mask))):
            add(1, "bit", words, (1-2*(pop[(words >> 8) & mask] & 1))*Y)
    for c in map(int, cuts):
        if c != min(orbit(c)):
            continue
        a, d = packed(c), packed(255 ^ c)
        u = ((a[:, None] << 8) | a).ravel()
        v = ((d[:, None] << 8) | d).ravel()
        w = u[:, None] | v
        if c <= min(orbit(255 ^ c)):
            powers(w, "whole")
        wh = {h: w[(u >> 8) == h][:, pop[v >> 8] % 2 == pop[h] % 2] for h in a}
        for h in a:
            if (c, h) == min(zip(orbit(c), orbit(h))):
                powers(wh[h], "fiber")
        for h, j in combinations(a, 2):
            if pop[h ^ j] != 2:
                continue
            if (c, h, j) != min((C, min(H, J), max(H, J))
                                for C, H, J in zip(orbit(c), orbit(h), orbit(j))):
                continue
            left, right = wh[h], wh[j]
            B, D = Y[left], Y[right]
            # tr[(X_h Y_j^T)(X_j Y_h^T)].
            gl = (X[right] @ B.T % P).T @ D % P
            gr = (X[left] @ D.T % P).T @ B % P
            add(2, "two-flip", np.vstack([left, right]), np.vstack([gl, gr]))


def mixed():
    def split(c):
        p, q = packed(c), packed(255 ^ c)
        for k in (0, 1):
            h, j = p[pop[p] % 2 == k], q[pop[q] % 2 == k]
            u = ((h[:, None] << 8) | p).ravel()
            v = ((j[:, None] << 8) | q).ravel()
            yield u[:, None] | v

    def mul(a, b, c):
        return (a @ b % P) @ c % P

    def flat(left, right, blocks):
        y = np.zeros(65536)
        for w in blocks:
            y[w] = mul(left[w], right[w].T, left[w])
        return y

    halves = [int(c) for c in cuts if c < 128]
    blocks = {c: list(split(c)) for c in halves}
    u = {c: flat(Y, X, blocks[c]) for c in halves}
    v = {c: flat(X, Y, blocks[c]) for c in halves}
    half = lambda c: min(c, 255 ^ c)
    pairs = {min((half(i), half(j)) for i, j in zip(orbit(c), orbit(d)))
             for c, d in permutations(halves, 2)}
    for c, d in sorted(pairs):
        g = flat(Y, v[d], blocks[c])
        for w in blocks[d]:
            g[w] += mul(u[c][w], X[w].T, Y[w])+mul(Y[w], X[w].T, u[c][w])
        add(3, "mixed", words, g % P)


def report(deg):
    h = [1]+[0]*R
    for k, n in sorted(deg.items()):
        h = [sum(h[j-l*k]*comb(n+l-1, l) for l in range(j//k+1)) for j in range(R+1)]
    for m in range(1, R+1):
        count = sum((n-(k == 1))*h[m-k] for k, n in deg.items() if k <= m)
        print(m, "products", count, "rank", h[m]-1, "augmented", h[m])


if __name__ == "__main__":
    generate()
    mixed()
    print("p", P, "columns", N, "rows", len(rows), Counter(kinds), flush=True)
    assert 256*P**2 < 2**53 and 4*I*R*P < 2**53
    a = np.array(rows)
    r = flint.nmod_mat(a.tolist(), P).rank()
    print("Jacobian rank >=", r, flush=True)
    if r != len(a):
        q, n = flint.nmod_mat(a.T.tolist(), P).nullspace()
        for j in range(min(n, 8)):
            print("dependence", [(i, kinds[i], int(q[i, j])) for i in range(len(a)) if q[i, j]][:24])
        raise ArithmeticError("dependent differential; no independence conclusion")
    report(Counter(k for k, tag in kinds))

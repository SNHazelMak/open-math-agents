"""Count exact unordered sextic orbit variables by Burnside's lemma."""
from collections import Counter
from itertools import combinations, permutations, product
from math import factorial
from time import perf_counter

from analysis.team_sdp_r7_gram import INV, np


def spaces(r):
    for piv in combinations(range(5), r):
        free = [(i, j) for i, p in enumerate(piv) for j in range(p+1, 5) if j not in piv]
        digits = np.array(list(product(range(5), repeat=len(free))), dtype=np.int16)
        x = np.zeros((len(digits), r, 5), dtype=np.int16)
        x[:, np.arange(r), piv] = 1
        for k, (i, j) in enumerate(free):
            x[:, i, j] = digits[:, k]
        yield piv, x


def cycle_type(perm):
    seen = set()
    lengths = []
    for i in range(6):
        if i not in seen:
            j, k = i, 0
            while j not in seen:
                seen.add(j)
                j, k = perm[j], k+1
            lengths.append(k)
    return tuple(sorted(lengths))


def null_basis(x):
    x = x.copy()
    n = len(x)
    piv = []
    for j in range(n):
        i = len(piv)
        for k in range(i, n):
            if x[k, j]:
                row = x[k] * INV[x[k, j]] % 5
                x[k] = x[i]
                x = (x - x[:, j, None]*row) % 5
                x[i] = row
                piv.append(j)
                break
    free = sorted(set(range(n)) - set(piv))
    b = np.zeros((len(free), n), dtype=np.int16)
    b[np.arange(len(free)), free] = 1
    b[:, piv] = -x[:len(piv), free].T % 5
    return b


def forms(c, pairs):
    r = len(c)
    if r <= 1:
        return 1
    i, j = map(np.array, zip(*pairs))
    a = c[i[:, None], i] * c[j[:, None], j] - c[j[:, None], i] * c[i[:, None], j]
    basis = null_basis((a.T - np.eye(len(pairs), dtype=np.int16)) % 5)
    k = len(basis)
    if r == 2:
        return 5**k
    if r == 3:
        return 5**k - 1
    coefficients = np.array(list(product(range(5), repeat=k)), dtype=np.int16) @ basis % 5
    a, b, c, d, e, f = coefficients.T
    return int(np.count_nonzero((a*f - b*e + c*d) % 5))


def run():
    t0 = perf_counter()
    types, reps = Counter(), {}
    for p in permutations(range(6)):
        ty = cycle_type(p)
        types[ty] += 1
        reps[ty] = p
    total = 0
    reduced = np.zeros(7, dtype=np.int64)
    for ty, p in sorted(reps.items()):
        ranks = []
        for r in range(5):
            pairs = list(combinations(range(r), 2))
            by_c = Counter()
            by_c_degree = Counter()
            for piv, x in spaces(r):
                x6 = np.concatenate((x, -x.sum(axis=2, keepdims=True) % 5), axis=2)
                y = x6[:, :, p[:5]]
                c = y[:, :, piv]
                fixed = (c @ x % 5 == y).all(axis=(1, 2))
                inv = c[fixed]
                vals, counts = np.unique(inv.reshape(len(inv), r*r), axis=0, return_counts=True)
                by_c.update({tuple(v): int(n) for v, n in zip(vals, counts)})
                xf = x6[fixed]
                nonzero = (xf != 0).any(axis=1)
                keep = np.ones(len(xf), dtype=bool)
                for i, j in combinations(range(6), 2):
                    keep &= ~((nonzero[:, i]) & ((xf[:, :, i]+xf[:, :, j]) % 5 == 0).all(axis=1))
                rows = np.column_stack((inv[keep].reshape(keep.sum(), r*r), nonzero[keep].sum(1)))
                vals, counts = np.unique(rows, axis=0, return_counts=True)
                by_c_degree.update({(tuple(v[:-1]), int(v[-1])): int(n) for v, n in zip(vals, counts)})
            formcount = {c: forms(np.array(c, dtype=np.int16).reshape(r, r), pairs) for c in by_c}
            ranks.append(sum(mult * formcount[c] for c, mult in by_c.items()))
            for (c, degree), mult in by_c_degree.items():
                reduced[degree] += types[ty]*mult*formcount[c]
        total += types[ty]*sum(ranks)
        print(f"cycles={ty} multiplicity={types[ty]} fixed ordered orbits by rank={ranks}")
    assert total % factorial(6) == 0
    assert not np.any(reduced % factorial(6))
    print(f"sextic variables before pin/affine elimination={total//factorial(6)}")
    print(f"pin-normal-form orbit counts by residual degree 0..6={(reduced//factorial(6)).tolist()}")
    print(f"exact orbit count wall={perf_counter()-t0:.3f}s")


if __name__ == "__main__":
    run()

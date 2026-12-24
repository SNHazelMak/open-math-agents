"""EE2 full-cover certificate. Run with Python 3.9+; no dependencies."""
from functools import lru_cache
from itertools import permutations, product


def span(vs):
    """All evaluations in binary mask order, including repetitions."""
    a = [0]
    for x in vs:
        a += [v ^ x for v in a]
    return a


def rank(vs):
    return len(set(span(vs))).bit_length() - 1


def plus(a, b):
    return tuple(x ^ y for x, y in zip(a, b))


def rowsum(A):
    ar = [(0,) * len(A[0])]
    for row in A:
        ar += [plus(r, row) for r in ar]
    return ar


def trans(A):
    return tuple(zip(*A))


def test(A):
    return all(rank(row) >= 2 for row in rowsum(A)[1:])


def fixed_extension(xs, bit):
    n = 1 << max(xs).bit_length()
    for v in range(n):
        if ((v >> 1) & 1) == bit:
            yield v
    yield n + 2 * bit


def ee():
    # Keep bit 0 for alpha, bit 1 for u. All additional bits are fixed.
    for a, b, c, d, e in product(range(2), repeat=5):
        if not (a * e ^ b * d):
            continue
        for L in fixed_extension([2], a):
            if L < 2:
                continue
            for S in fixed_extension([2, L], d):
                if rank([L, S, 1]) < 3:
                    continue
                for X in fixed_extension([2, L, S], b):
                    for M in fixed_extension([2, L, S, X], c ^ a):
                        A = ((a, b, L), (L ^ c, X, M), (d, e, S))
                        if test(A) and test(trans(A)):
                            yield A


def normal(A):
    """Recode the output span by first independence."""
    B = {0: 0}
    for row in A:
        for v in row:
            if v not in B:
                n = len(B)
                B.update({x ^ v: y ^ n for x, y in B.items()})
    return tuple(tuple(B[v] for v in row) for row in A)


@lru_cache(None)
def profile(A):
    values = [span(row) for row in rowsum(A)[1:]]
    sizes = [len(set(row)) for row in values]
    if min(sizes) < 4:
        return None
    return sorted(
        tuple(sorted(s for r, s in zip(values, sizes) if r[j] == 0))
        for j in range(1, 16)
    )


def regular(B, tn):
    f, g, h = B
    lines = [(tn, (0,) + f, (0,) + v) for v in (g, h, plus(g, h))]
    p, q, r = [profile(normal(line)) for line in lines]
    return p is not None and p == q == r


def bases(pen):
    # Bases f,t and u,x,y of the kernel pencil, with f(u)=0.
    E = rowsum(pen)[1:]
    for r, s in permutations(E, 2):
        if rank(r) != 2:
            continue
        rr, ss = span(r), span(s)
        k = rr.index(0, 1)
        for i, j in permutations(range(1, 8), 2):
            if rank([k, i, j]) == 3:
                yield ((rr[i], rr[j]), (ss[k], ss[i], ss[j]))


def embeddings(pen, B):
    f = B[0]
    maxv = max(sum(B, ()))
    for (v, w), ss in bases(pen):
        D = {0: 0, v: f[1], w: f[2], v ^ w: f[1] ^ f[2]}

        def fill(i, d):
            if i == 3:
                a, x, y = [d[z] for z in ss]
                yield (a, 0, x, y)
            elif ss[i] in d:
                yield from fill(i + 1, d)
            else:
                # Any vector in the old span or one fresh basis vector.
                n = 1 << max(maxv, *d.values()).bit_length()
                for z in range(n + 1):
                    if z not in d.values():
                        more = {k ^ ss[i]: t ^ z for k, t in d.items()}
                        yield from fill(i + 1, d | more)

        yield from fill(0, D)


def marked(A):
    # Transport f to a rank-two row of the transpose, w to its kernel.
    T = rowsum(trans(A))
    for i, row in enumerate(T[1:], 1):
        if rank(row) != 2:
            continue
        k = span(row).index(0, 1)
        j = next(v for v in range(1, 8) if v != i)
        b = next(v for v in range(1, 8) if v not in span([i, j]))
        x = next(v for v in range(1, 8) if v != k)
        y = next(v for v in range(1, 8) if v not in span([k, x]))
        yield normal(tuple(tuple(span(T[r])[p] for p in (k, x, y)) for r in (i, j, b)))


def full():
    As = set(map(normal, ee()))
    seen = set()
    survivors = 0
    for A in sorted(As):
        for B in marked(A):
            for tn in set(embeddings(A[:2], B)):
                if (B, tn) in seen:
                    continue
                seen.add((B, tn))
                if regular(B, tn):
                    survivors += 1
    print("theta, marked pairs, equal valid triples:", len(As), len(seen), survivors)
    if survivors:
        raise RuntimeError("unexpected surviving tensor")


if __name__ == "__main__":
    full()

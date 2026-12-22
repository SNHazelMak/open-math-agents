"""Evaluate the observables directly and check a simultaneous derivative by interpolation."""
from itertools import combinations, permutations
from math import comb
import spectral as s
from spectral import P, R, Y, X, np, cuts, orbit, words


def flatten(c):
    # Sort words by the row and column high/low indices, without parity compression.
    def lane(c):
        pos = [i for i in range(8) if c >> i & 1]
        return sum(((words >> (i+q)) & 1) << (j+q//2)
                   for j, i in enumerate(pos) for q in (0, 8))
    return np.argsort(256*lane(c)+lane(c ^ 255)).reshape(256, 256)


layouts = {int(c): flatten(int(c)) for c in cuts}
halves = sorted(c for c in layouts if c <= 127)
bit = [i for i in range(256) if i == min(min(orbit(i)), min(orbit(i ^ 255)))]
pairs = sorted({min((min(a, 255-a), min(b, 255-b)) for a, b in zip(orbit(h), orbit(k)))
                for h, k in permutations(halves, 2)})


def evaluate(x):
    def traces(a):
        b = a
        for _ in range(2, R+1):
            b = b @ a % P
            values.append(np.trace(b))

    values = [np.sum((1-2*(s.pop[(words >> 8) & i] & 1))*x*Y) for i in bit]
    left, right = {}, {}
    for c, w in layouts.items():
        if c > 127 and c != min(orbit(c)):
            continue
        G = x[w] @ Y[w].T % P
        if c <= 127:
            left[c], right[c] = np.empty_like(x), np.empty_like(x)
            left[c][w], right[c][w] = G.T @ Y[w] % P, G @ x[w] % P
        if c != min(orbit(c)):
            continue
        if c <= min(orbit(255 ^ c)):
            traces(G)
        h = (w[:, 0] >> 8) & c
        masks = np.unique(h)
        for a in masks:
            if (c, a) == min(zip(orbit(c), orbit(a))):
                traces(G[np.ix_(h == a, h == a)])
        for a, b in combinations(masks, 2):
            if int(a ^ b).bit_count() == 2 and (c, a, b) == min(
                    (C, min(i, j), max(i, j)) for C, i, j in zip(orbit(c), orbit(a), orbit(b))):
                values.append(np.sum(G[np.ix_(h == a, h == b)]*G.T[np.ix_(h == a, h == b)]))
    values.extend(left[c] @ right[d] for c, d in pairs)
    return np.asarray(values, dtype=np.int64) % P


if __name__ == "__main__":
    s.generate()
    s.mixed()
    v = np.random.default_rng(173).integers(P, size=s.N, dtype=np.int64)
    dz = np.r_[v, np.zeros(8192-s.N, dtype=np.int64)]
    z = dz[s.addr]*s.phase % P
    f = evaluate(X)
    derivative = np.zeros_like(f)
    for j in range(1, R+1):
        coefficient = ((-1)**(j+1)*comb(R, j)*pow(j, -1, P)) % P
        derivative += coefficient*(evaluate((X+j*z) % P)-f)
    assert not np.any((derivative - np.array(s.rows, dtype=np.int64) @ v) % P)
    print("Exact direction check:", len(f), "observables, nodes 0 through", R, "all residuals zero")

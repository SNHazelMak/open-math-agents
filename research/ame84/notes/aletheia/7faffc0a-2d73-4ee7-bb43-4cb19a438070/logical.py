"""Logical three-qubit coefficient / projector rows, including all physical cuts."""
from graph_data import *


def inner(i, j):
    return (((i & 7) & (j >> 3)) ^ ((j & 7) & (i >> 3))).bit_count() & 1


def phase(i, j):
    y = lambda n: ((n & 7) & (n >> 3)).bit_count()
    return (y(i) + y(j) - y(i ^ j) + 2*((i >> 3) & j & 7).bit_count()) % 4


PH = np.array([[(1, 0, -1, 0)[phase(i, j)] for j in range(64)] for i in range(64)])
W = np.array([[1-2*inner(i, j) for j in range(64)] for i in range(64)])


def lagrangians():
    spaces = {(0,)}
    for _ in range(3):
        spaces = {tuple(sorted((*u, *(i ^ j for j in u)))) for u in spaces
                  for i in range(1, 64) if i not in u and all(not inner(i, j) for j in u)}
    assert len(spaces) == 135
    return sorted(spaces)


def chart(code):
    rows, bits, ax, shifts, twist, _, counts = graph_data(code)
    span = [0]
    bs = []
    for s in shifts:
        if s not in span:
            bs.append(int(s))
            span.extend([int(s) ^ x for x in span])
    logz = sum((COUNT[I & s] % 2) << j for j, s in enumerate(bs))
    # Base-4 packing for support masks, one bit in each ququart.
    C = np.zeros((256, 64), np.int32)
    for t, b in enumerate(span):
        n = I | (ax ^ b)
        supp = sum((((n | (n >> 1)) >> (2*i)) & 1) << i for i in range(8))
        C[:, t::8] = np.bincount(supp*8 + logz.astype(np.int32), minlength=2048).reshape(256, 8)
    low = np.array([i.bit_count() for i in range(256)])
    nw = np.stack([C[low == j].sum(axis=0) for j in range(9)])
    assert np.array_equal(nw[:5].sum(axis=0)-np.eye(1, 64, dtype=int)[0], counts.T.flatten())
    cuts = C.copy()
    for j in range(8):
        cuts[(I[:256] & (1 << j)) != 0] += cuts[(I[:256] & (1 << j)) == 0]
    assert np.all(cuts[255] == 8192)
    for r in cuts:
        assert np.all((r == 0) | (r == r[0]))
    return nw, cuts, (bs, span, logz, ax, twist)


def screens():
    from scipy.optimize import linprog
    gs = lagrangians()
    for tag, code in CASES.items():
        nw, _, _ = chart(code)
        if nw[1:5, 0].sum():
            print(tag, "bad scalar", int(nw[1:5, 0].sum()), flush=True)
            continue
        h = nw[1:4].sum(axis=0)
        lp = linprog(nw[4], A_eq=np.vstack((W - 8*np.eye(64), np.eye(1, 64))),
                     b_eq=np.r_[np.zeros(64), 1], bounds=[(0, 0) if x else (0, 1) for x in h],
                     method="highs")
        assert lp.success
        cand = sorted((int(nw[4, list(g)].sum()), list(g)) for g in gs if not h[list(g)].any())
        print(tag, "MW least A4", lp.fun, "best stabilizer atom", cand[0], flush=True)


if __name__ == "__main__":
    screens()

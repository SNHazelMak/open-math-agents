"""Independent construction of the projected matrix from the saved generator lists."""
from orbits import W, good, turns, gen, group, weight, spectrum, np
from rank import run, threadpool_limits
from scipy.sparse import coo_matrix


def check_words():
    # Recompute distance by counting unequal two-bit lanes.
    assert np.array_equal(weight, sum(((W >> (2*i)) & 3) != 0 for i in range(8)))
    assert np.all(weight[turns[1:, good] ^ good] >= 5)
    for g in gen:
        used = set()
        for j in range(8):
            z = (g >> (2*j)) & 3
            for k in range(8):
                x = (W >> (2*k)) & 3
                p = z[np.arange(4) << (2*k)]
                if len(set(p)) == 4 and np.array_equal(p[x], z):
                    used.add(k)
        assert len(used) == 8
    return group(good)


def complete(T):
    # Literal eight-term sum for every character, both orientations of all cuts.
    chars = W[(W != 0) & (weight <= 4)]
    parity = np.array([(-1)**i.bit_count() for i in range(65536)], dtype=np.int8)
    expect = {a.tobytes() for a in T[1:]} | {(-a).tobytes() for a in T[1:]}
    expect.add(np.zeros(len(good), dtype=np.int8).tobytes())
    for chunk in np.array_split(chars, 48):
        q = sum(parity[chunk[:, None] & a] for a in turns[:, good])
        assert all(s.tobytes() in expect for s in q)
    print("nontrivial Fourier characters checked", len(chars), flush=True)


def sample_edges(f, roots):
    far, rect = f["far"], f["rect"]
    assert all(0 <= a.min() and a.max() < len(good) for a in (far, rect))
    assert np.all(weight[good[far[0]] ^ turns[:, good[far[1]]]] > 4)
    assert np.all(np.diff(np.sort(rect, axis=0), axis=0) > 0)
    pt = [good[rect[0]]]
    for k in (1, 2, 3, 0):
        candidates = turns[:, good[rect[k]]]
        d = weight[pt[-1] ^ candidates]
        assert np.all(d.min(axis=0) == 4) and np.all((d == 4).sum(axis=0) == 1)
        pt.append(np.take_along_axis(candidates, d.argmin(axis=0)[None, :], axis=0)[0])
    a, b, c, d, e = pt
    assert np.all(a == e) and np.all((a ^ b ^ c ^ d) == 0)
    assert np.all(weight[a ^ c] == 8) and np.all(weight[b ^ d] == 8)
    supports = sum(((((a ^ b) >> (2*j)) & 3) != 0).astype(int) << j for j in range(8))
    assert len(np.unique(supports)) == 70
    bins, signs = f["bins"], f["signs"]
    assert bins.min() == 0 and bins.max() == 10341 and np.all(abs(signs) == 1)
    assert len(bins) == len(signs) == len(roots)+far.shape[1]+rect.shape[1]
    chunks = []
    for k, (begin, end) in enumerate(zip((0, len(roots), len(roots)+far.shape[1]),
                                         (len(roots), len(roots)+far.shape[1], len(bins)))):
        pairs = ([(roots, roots)], [far, far[::-1]],
                 [(rect[t], rect[(t+s) % 4]) for t in range(4) for s in (-1, 1)])[k]
        for a, b in pairs:
            chunks.append(np.stack([a, b, bins[begin:end], signs[begin:end]]))
    print("self/far/rectangle generators", len(roots), far.shape[1], rect.shape[1],
          "all 70 supports covered", flush=True)
    return np.hstack(chunks).astype(np.int32)


def build(f):
    G = check_words()
    assert len(G) == 512
    root = G.min(axis=0)
    roots = np.unique(root)
    u, v, col, sign = sample_edges(f, roots)
    _, T = spectrum(good)
    T = 2*T
    complete(T)
    masks = f["channels"]
    assert masks.shape == (len(roots), len(T)) and not masks[:, 0].any()
    out = np.zeros((masks.sum()+1, 10342), dtype=np.int32)
    np.add.at(out[-1], col, sign)
    offset = 0
    for i, mask in zip(roots, masks):
        stab = np.flatnonzero(G[:, i] == i)
        S = sum(T[:, G[k]].astype(np.int16) for k in stab)
        live = S[mask]
        allowed = {r.tobytes() for r in live} | {(-r).tobytes() for r in live}
        allowed.add(np.zeros(len(good), dtype=np.int16).tobytes())
        assert all(s.tobytes() in allowed for s in S[1:])
        # Transport the first endpoint to i, then sum over its stabilizer.
        ids = np.flatnonzero(root[u] == i)
        choice = np.argmax(G[:, u[ids]] == i, axis=0)
        j = G[choice, v[ids]]
        a = coo_matrix((sign[ids], (col[ids], j)), shape=(10342, len(good))).tocsr()
        assert int(np.bincount(col[ids]).max())*int(abs(live).max()) < 2**31
        out[offset:offset+len(live)] = (a @ live.astype(np.int32).T).T
        offset += len(live)
    assert not np.any(out[:-1] % 2)
    out[:-1] //= 2
    print("matrix", out.shape, "nonzeros", np.count_nonzero(out), flush=True)
    return out


if __name__ == "__main__":
    with threadpool_limits(8), np.load("relations.npz", allow_pickle=False) as f:
        A = build(f)
        run(A, f["D"])

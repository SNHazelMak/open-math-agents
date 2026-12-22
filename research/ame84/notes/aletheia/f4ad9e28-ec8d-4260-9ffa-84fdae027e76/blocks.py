"""Twisted two-pair test: exact dual space built from far pairs and rectangles."""
from orbits import W, good, weight, turns, canon, pop, spectrum, gen, np

N = len(good)
idx = np.full(65536, -1, dtype=np.int32)
idx[good] = np.arange(N)
idx = idx[canon]
cuts = 3*W[(weight == 4) & ((W & 0xaaaa) == 0)]
freq, T = spectrum(good)
assert len(freq) == 937 and freq[0] == 0
kernel = [298, 305, 315, 317]
assert np.all(T[kernel].sum(axis=0) == 0)


def action():
    # Correspondence between Fourier channels before/after a turn.
    signed = np.zeros(65536, dtype=np.int32)
    for k in range(4):
        p = turns[k, freq] ^ turns[k, 0]
        signs = 1-2*(pop[p & turns[k, 0]] % 2)
        signed[p] = np.arange(len(freq))*signs
    acts = []
    for g in gen:
        tr = sum((pop[(g[1 << j] ^ g[0]) & freq].astype(np.int32) % 2) << j
                 for j in range(16))
        h = signed[tr]*(1-2*(pop[g[0] & freq] % 2))
        p = idx[g[good]]
        assert np.all(p >= 0) and np.all(h[1:])
        assert np.array_equal(T[1:, p], np.sign(h[1:, None])*T[abs(h[1:])])
        acts.append((p, h))
    gs = {}
    todo = [(np.arange(N), np.arange(len(freq)))]
    while todo:
        x, y = todo.pop()
        key = x.astype(np.int32).tobytes()
        if key in gs:
            assert np.array_equal(gs[key][1], y)
            continue
        gs[key] = x, y
        todo.extend((g[x], np.sign(h)*y[abs(h)]) for g, h in acts)
    G, H = (np.array(x, dtype=np.int32) for x in zip(*gs.values()))
    assert len(G) == 512
    return signed, G, H, [abs(h) for _, h in acts]


channel, G, H, generators = action()
root = G.min(axis=0)
roots = np.unique(root)
back = G.argmin(axis=0)
labels = np.zeros((N, len(freq)), dtype=np.int32)
block = {}
M = 0
for i in roots:
    stab = np.flatnonzero(G[:, i] == i)
    h = H[stab]
    low = abs(h).min(axis=0)
    keep = np.where(abs(h) == low, np.sign(h), 0)
    pos, neg = keep.max(axis=0), keep.min(axis=0)
    sign = pos+neg
    sign = np.where(abs(sign) == 2, sign//2, sign)
    live = np.flatnonzero((sign != 0) & (low == np.arange(len(freq))))
    ids = np.zeros(len(freq), dtype=np.int32)
    ids[live] = np.arange(M+1, M+1+len(live))
    labels[i] = ids[low]*sign
    k = np.flatnonzero(root == i)
    fwd = H[np.argmax(G[:, i, None] == k, axis=0)]
    labels[k] = np.sign(fwd)*labels[i, abs(fwd)]
    block[i] = M, live, stab
    M += len(live)


def skew_reps():
    seen = np.zeros((len(freq), len(freq)), dtype=bool)
    for s in range(1, len(freq)):
        for t in np.flatnonzero(~seen[s, s+1:])+s+1:
            if seen[s, t]:
                continue
            a, b = abs(H[:, s]), abs(H[:, t])
            seen[np.minimum(a, b), np.maximum(a, b)] = True
            yield s, t


def syzygies():
    def row(ids, coeff):
        a = np.zeros(M+1, dtype=np.int32)
        np.add.at(a, abs(ids), np.sign(ids)*coeff)
        return a[1:]

    for i in roots:
        yield row(labels[i, kernel], 1)
        for c in cuts[:35]:
            mask = (((W & c) == 0) | ((W & c) == W)) & (channel != 0)
            s = channel[mask]
            co = (1-2*(pop[W[mask] & good[i]] & 1)) * (1-2*((W[mask] & c) != 0))
            yield row(labels[i, abs(s)]*np.sign(s), co)
    for s, t in skew_reps():
        yield row(labels[:, s], T[t]) - row(labels[:, t], T[s])


def far_pairs():
    for i in roots:
        js = np.flatnonzero(weight[turns[:, good] ^ good[i]].min(axis=0) > 4)
        stab = block[i][2]
        js = np.unique(G[stab][:, js].min(axis=0))
        for j in js[root[js] >= i]:
            if root[j] == i and G[G[:, j] == i, i].min() < j:
                continue
            yield i, j


def rectangles(rng, n):
    m = 200000
    while n:
        x = rng.choice(good, m)
        z = sum((rng.integers(1, 4, m, dtype=np.int32) << (2*j)) for j in range(8))
        y = x ^ z
        a = x ^ (z & rng.choice(cuts, m))
        b = z ^ a
        valid = (idx[y] >= 0) & (idx[a] >= 0) & (idx[b] >= 0)
        valid &= (idx[x] != idx[y]) & (idx[a] != idx[b])
        for u, v in ((x, a), (y, b), (x, b), (y, a)):
            valid &= np.all(weight[turns[1:, u] ^ v] > 4, axis=0)
        q = np.flatnonzero(valid)[:n]
        yield np.stack([idx[u[q]] for u in (x, a, y, b)])
        n -= len(q)


def samples(ncols=10342, nrect=90000, seed=1821):
    rng = np.random.default_rng(seed)
    far = np.array(list(far_pairs()), dtype=np.int32).T
    rect = np.concatenate(list(rectangles(rng, nrect)), axis=1)
    nr = len(roots)
    nf = far.shape[1]
    bins = np.arange(nr+nf+nrect)
    for offset in range(0, len(bins), ncols):
        bins[offset:offset+ncols] = rng.permutation(ncols)[:len(bins)-offset]
    signs = rng.choice([-1, 1], len(bins)).astype(np.int32)
    channels = np.zeros((nr, len(freq)), dtype=bool)
    for i, r in enumerate(roots):
        channels[i, block[r][1]] = True
    return dict(far=far, rect=rect, bins=bins, signs=signs, channels=channels)


def matrix(ncols=10342, nrect=90000, seed=1821):
    data = samples(ncols, nrect, seed)
    far, rect, bins = (data[k] for k in ("far", "rect", "bins"))
    u = np.concatenate([roots, far[0], far[1], *rect, *rect])
    v = np.concatenate([roots, far[1], far[0], *np.roll(rect, 1, axis=0),
                        *np.roll(rect, -1, axis=0)])
    nr = len(roots)
    nf = far.shape[1]
    w = np.concatenate([np.arange(nr), nr+np.tile(np.arange(nf), 2),
                        nr+nf+np.tile(np.arange(nrect), 8)])
    col = bins[w]
    coeff = data["signs"][w]
    coord = G[back[u], v]
    A = np.zeros((M+1, ncols), dtype=np.int32)
    np.add.at(A[-1], col, coeff)
    for i in roots:
        j, live, stab = block[i]
        b = sum(T[live][:, G[k]].astype(np.int16) for k in stab)
        q = np.flatnonzero(root[u] == i)
        np.add.at(A[j:j+len(live)].T, col[q], b[:, coord[q]].T*coeff[q, None])
    print("generators", nr, nf, nrect, "compressed", A.shape, flush=True)
    return A


if __name__ == "__main__":
    print("rows", M, "skew orbits", len(list(skew_reps())), flush=True)
    D = np.array(list(syzygies()))
    print("raw syzygies", D.shape, "peak", abs(D).max(), flush=True)
    A = matrix(64, 100, 1)
    check = D.astype(float) @ A[:-1].astype(float)
    print("residual", abs(check).max(), np.count_nonzero(np.any(check, axis=1)), flush=True)
    assert not np.any(check)

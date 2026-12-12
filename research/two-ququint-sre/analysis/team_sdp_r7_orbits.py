"""Fast exact lookup of the six-label symplectic orbits by row-space stabilizers."""
from collections import deque
from itertools import combinations, permutations, product
from time import perf_counter

from analysis.team_sdp_r7_counts import spaces
from analysis.team_sdp_r7_gram import INV, P, np, pairing, sextic_keys

PERM = np.array(list(permutations(range(6))), dtype=np.int16)
G = np.array([[1, 0, 2, 3, 4, 5], [1, 2, 3, 4, 5, 0]])
POW = 5**np.arange(19, -1, -1, dtype=np.int64)
NEG = (-P) % 5 @ np.array([125, 25, 5, 1])


def reduce_space(x):
    mat = np.zeros((len(x), 4, 5), dtype=np.int16)
    mat[:, :x.shape[1]] = x
    rank = np.zeros(len(x), dtype=np.int16)
    pivot = np.full((len(x), 4), 5, dtype=np.int16)
    for j in range(5):
        nonzero = (mat[:, :, j] != 0) & (np.arange(4) >= rank[:, None])
        i = np.flatnonzero(nonzero.any(axis=1))
        v, r = nonzero[i].argmax(axis=1), rank[i]
        row = mat[i, v] * INV[mat[i, v, j], None] % 5
        mat[i, v] = mat[i, r]
        mat[i] = (mat[i] - mat[i, :, j, None]*row[:, None, :]) % 5
        mat[i, r] = row
        pivot[i, r] = j
        rank[i] += 1
    return mat.reshape(-1, 20) @ POW, pivot, rank


class Orbits:
    def __init__(self):
        self.tables = []
        self.size = 0
        self.by_degree = np.zeros(7, dtype=int)
        self.normal_id = []
        for r in range(5):
            self._build(r)
        self.normal_id = np.array(self.normal_id)

    def _build(self, r):
        x = np.concatenate([x for _, x in spaces(r)])
        sorted_key, pivot, _ = reduce_space(x)
        order = sorted_key.argsort()
        x, sorted_key, pivot = x[order], sorted_key[order], pivot[order, :r]
        x6 = np.concatenate((x, -x.sum(axis=2, keepdims=True) % 5), axis=2)
        edges = np.array([np.searchsorted(sorted_key, reduce_space(x6[:, :, g[:5]])[0]) for g in G])
        rep = np.full(len(x), -1, dtype=int)
        tau = np.zeros((len(x), 6), dtype=np.int16)
        lookup = np.full((len(x), r), -1, dtype=np.int16)
        form_index = []
        normal_candidates = []
        pairs = list(combinations(range(r), 2))
        weights = 5**np.arange(len(pairs)-1, -1, -1)
        ff = np.array(list(product(range(5), repeat=len(pairs))), dtype=np.int16)
        valid = np.ones(len(ff), dtype=bool)
        if r == 3:
            valid[0] = False
        if r == 4:
            a, b, c, d, e, f = ff.T
            valid = (a*f - b*e + c*d) % 5 != 0
        for pos in range(len(x)):
            if rep[pos] >= 0:
                continue
            ix = len(form_index)
            rep[pos], tau[pos] = ix, np.arange(6)
            todo = deque([pos])
            while todo:
                node = todo.popleft()
                lookup[node] = np.argsort(tau[node])[pivot[pos]]
                for j, g in enumerate(G):
                    dest = edges[j, node]
                    if rep[dest] == -1:
                        rep[dest] = ix
                        tau[dest] = tau[node, g]
                        todo.append(dest)
            y = x6[pos][:, PERM[:, :5]].transpose(1, 0, 2)
            c = y[:, :, pivot[pos]]
            c = np.unique(c[(c @ x[pos] % 5 == y).all(axis=(1, 2))], axis=0)
            codes = np.arange(len(ff))
            if pairs:
                i, j = map(np.array, zip(*pairs))
                for m in c:
                    a = m[i[:, None], i]*m[j[:, None], j] - m[j[:, None], i]*m[i[:, None], j]
                    np.minimum(codes, ((ff @ a) % 5) @ weights, out=codes)
            unq, inv = np.unique(codes[valid], return_inverse=True)
            assert valid[unq].all()
            ftable = np.full(len(ff), -1, dtype=int)
            ftable[valid] = inv + self.size
            self.size += len(unq)
            form_index.append(ftable)
            nonzero = (x6[pos] != 0).any(axis=0)
            has_pair = any(nonzero[i] and ((x6[pos, :, i] + x6[pos, :, j]) % 5 == 0).all()
                           for i, j in combinations(range(6), 2))
            if not has_pair:
                degree = int(nonzero.sum())
                self.by_degree[degree] += len(unq)
                normal_candidates.extend(range(self.size-len(unq), self.size))
        self.normal_id.extend(normal_candidates)
        self.tables.append((sorted_key, rep, lookup, np.array(form_index), pairs, weights))

    def ids(self, labels):
        labels = np.asarray(labels, dtype=np.int16)
        x = P[labels]
        assert not np.any(x.sum(axis=1) % 5)
        code, _, rank = reduce_space(x[:, :5].transpose(0, 2, 1))
        out = np.full(len(labels), -1, dtype=int)
        for r, (sorted_key, rep, lookup, form, pairs, weights) in enumerate(self.tables):
            take = np.flatnonzero(rank == r)
            pos = np.searchsorted(sorted_key, code[take])
            piv = x[take[:, None], lookup[pos]]
            if pairs:
                i, j = map(np.array, zip(*pairs))
                k = pairing(piv[:, i], piv[:, j]) @ weights
            else:
                k = 0
            out[take] = form[rep[pos], k]
        assert (out >= 0).all()
        return out

    def pinned(self, labels):
        x = np.asarray(labels, dtype=np.int16).copy()
        n = np.zeros(len(x), dtype=np.int16)
        for i, j in combinations(range(6), 2):
            hit = (x[:, i] != 0) & (NEG[x[:, i]] == x[:, j])
            x[hit, i] = x[hit, j] = 0
            n += hit
        return self.ids(x), n


def run():
    start = perf_counter()
    a = Orbits()
    assert a.size == 18207
    assert a.by_degree.tolist() == [1, 0, 0, 4, 18, 318, 17023]
    print(f"orbit lookup size={a.size} pin-normal-form={a.by_degree.tolist()} wall={perf_counter()-start:.3f}s")
    rng = np.random.default_rng(72)
    x = rng.integers(0, 625, size=(800, 6))
    x[:, -1] = (-P[x[:, :5]].sum(axis=1)) % 5 @ np.array([125, 25, 5, 1])
    y = x[:, [0, 4, 2, 3, 1, 5]]
    v = P[262]
    z = (P[y] + pairing(P[y], v)[..., None]*v) % 5 @ np.array([125, 25, 5, 1])
    ids = a.ids(np.concatenate((x, y, z)))
    assert np.array_equal(ids[:800], ids[800:1600]) and np.array_equal(ids[:800], ids[1600:])
    slow = sextic_keys(x[:40])
    assert np.array_equal(slow[:, None] == slow, ids[:40, None] == ids[:40])
    print(f"exact orbit lookup audit wall={perf_counter()-start:.3f}s")


if __name__ == "__main__":
    run()

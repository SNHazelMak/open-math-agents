"""Exact Weyl-inverted amplitude cuts, starting with a computational line."""
import gzip
import json
from collections import defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path
from time import process_time

from analysis.team_sdp_r7_counts import spaces
from analysis.team_sdp_r7_gram import np
from analysis.team_sdp_r7_orbits import Orbits
from analysis.team_sdp_r8_galois import similitude


BASE = 4 * 25**6 * 26**3
W = np.array([26**3, 26**2, 26, 1], dtype=np.int64)
TABLE = np.array(list(product(range(5), repeat=5)), dtype=np.int16)
FREQ = np.column_stack((TABLE, -TABLE.sum(axis=1) % 5))
COS_A = np.array([4, -1, -1, -1, -1])
COS_B = np.array([0, 1, -1, -1, 1])


def padded(x):
    return np.concatenate((x, -x.sum(axis=-1, keepdims=True) % 5), axis=-1)


def read(suffix):
    return json.loads(gzip.decompress(Path(f"analysis/team_sdp_r9_{suffix}.json.gz").read_bytes()))


def labels(u, v1, v2):
    ans = np.broadcast_to(125*u, v1.shape).copy()
    ans += 5*v1 + v2
    return ans


class Line:
    def __init__(self, orbit):
        self.orbit = orbit

    @lru_cache(None)
    def stencil(self, u):
        u = np.array(u, dtype=np.int16)
        groups = []
        if not u.any():
            for rank in (1, 2):
                x = padded(np.concatenate([x for _, x in spaces(rank)]))
                v1 = x[:, 0]
                v2 = x[:, 1] if rank == 2 else np.zeros_like(v1)
                ids, n = self.orbit.pinned(labels(u, v1, v2))
                groups.append((x, ids, W[n]))
            return groups
        i = np.flatnonzero(u)[0]
        for v1 in FREQ[FREQ[:, i] == 0]:
            hit = np.flatnonzero(v1)
            use = FREQ[:, i] == 0
            if len(hit):
                use &= FREQ[:, hit[0]] == 0
            v2 = FREQ[use]
            has_v2 = np.any(v2, axis=1)
            pivot = np.argmax(v2 != 0, axis=1)
            use = ~has_v2 | (v2[np.arange(len(v2)), pivot] == 1)
            v2 = v2[use]
            ids, n = self.orbit.pinned(labels(u, np.broadcast_to(v1, v2.shape), v2))
            weight = W[n] * np.where(has_v2[use], 4, 1) * (125 if len(hit) else 25)
            groups.append((v1, ids, weight))
        v, ids, weight = zip(*groups)
        return np.array(v), ids, weight

    @lru_cache(None)
    def row(self, a, b):
        a, b = np.array(a), np.array(b)
        assert sum(a-b) % 5 == sum(a*a-b*b) % 5 == 0
        u, m = (b-a) % 5, (3*(a+b)) % 5
        if u.any():
            # Canonicalize the shift row under permutations and line scaling.
            choices = [tuple(sorted((k*u % 5).tolist())) for k in range(1, 5)]
            k = choices.index(min(choices))+1
            m = (k*m)[np.argsort(k*u % 5)] % 5
            v1, ids, weights = self.stencil(tuple(sorted(k*u % 5)))
            e = v1 @ m % 5
            sums = []
            for tab in (COS_A, COS_B):
                x = np.zeros(self.orbit.size, dtype=np.int64)
                for i, w, c in zip(ids, weights, tab[e]):
                    if c:
                        # Repeated orbit IDs must be counted with multiplicities.
                        np.add.at(x, i, c*w)
                sums.append(x)
        else:
            sums = [np.zeros(self.orbit.size, dtype=np.int64) for _ in range(2)]
            sums[0][0] = 4*W[0]
            for rank, (x, ids, w) in enumerate(self.stencil((0,)*6), 1):
                zero = np.all(x @ m % 5 == 0, axis=1)
                np.add.at(sums[0], ids, w * np.where(zero, 96, -4) * (20 if rank == 2 else 1))
        # y is invariant under v -> -v: replace each root by its cosine.
        ix = np.flatnonzero(sums[0] | sums[1])
        return ix, sums[0][ix], sums[1][ix]


def rows(r, s):
    out = defaultdict(list)
    for a in combinations_with_replacement(range(5), r):
        for b in combinations_with_replacement(range(5), s):
            k = ((sum(a)-sum(b)) % 5,
                 (sum(x*x for x in a)-sum(x*x for x in b)) % 5)
            out[k].append((a, b))
    return out


def key(row, col):
    a, b = tuple(sorted(row[0]+col[1])), tuple(sorted(row[1]+col[0]))
    choices = []
    for t in range(5):
        for d in range(1, 5):
            x, y = tuple(sorted((d*j+t) % 5 for j in a)), tuple(sorted((d*j+t) % 5 for j in b))
            choices.append(tuple(sorted((x, y))))
    return min(choices)


def exact_value(row, a, b):
    i, c, d = row
    c, d = c.astype(object), d.astype(object)
    return (c @ a[i] + 5*(d @ b[i]), c @ b[i] + d @ a[i])


def scaled_center(a, b, den):
    scale = 2**75
    root = 2**100
    from math import isqrt
    lo = isqrt(5*root**2)
    hi = lo+1
    lower = ((a*root + b*(lo if b >= 0 else hi))*scale) // (BASE*den*root)
    upper = -((-((a*root + b*(hi if b >= 0 else lo))*scale)) // (BASE*den*root))
    assert upper-lower <= 2
    return (upper+lower)//2


def frozen():
    witness = read("candidate")
    a, b = (np.array(witness[k], dtype=object) for k in ("rational", "radical"))
    return a, b, witness["denominator"]


def exact_mm(a, b):
    if a.shape[1] < 400:
        return a @ b
    bits = 25
    radix = 1 << bits
    assert a.shape[1]*(radix-1)**2 < 2**63

    def split(q, transpose=False):
        if transpose:
            q = q.T.copy()
        mag = abs(q)
        sign = np.where(q >= 0, 1, -1)
        chunks = []
        while mag.any():
            data = np.asarray(sign*(mag % radix),dtype=np.int64)
            chunks.append(data.T if transpose else data)
            mag //= radix
        return chunks

    total = np.zeros((a.shape[0],b.shape[1]),dtype=object)
    right = split(b,transpose=True)
    for i,x in enumerate(split(a)):
        for j,y in enumerate(right):
            total += (x @ y).astype(object) << (bits*(i+j))
    return total


def cert_block(m, scale=2**75, error=2):
    n = len(m)
    eig, vec = np.linalg.eigh(np.array(m, dtype=float)/float(scale))
    lower = float(eig[0])
    if lower < 0:
        v = np.array([round(float(x)*2**45) for x in vec[:, 0]], dtype=object)
        top = v @ m @ v + error*sum(abs(v))**2
        bot = (v @ v)*scale
        if top < 0:
            from fractions import Fraction
            q = Fraction(top, bot)
            upper = Fraction(-((-q.numerator*10**16)//q.denominator), 10**16)
            return lower, f"negative Rayleigh <= {upper}"
    else:
        try:
            inv = np.linalg.inv(np.linalg.cholesky(np.array(m, dtype=float)/float(scale))).T
            u = np.array([[round(float(x)*2**40) for x in row] for row in inv], dtype=object)
            denom = scale*2**80
            defect = exact_mm(u.T,exact_mm(m,u)) - np.eye(n, dtype=np.int64).astype(object)*denom
            col = abs(u).sum(axis=0)
            if 2*(max(abs(defect).sum(axis=1)) + error*max(col)*sum(col)) < denom:
                return lower, "certified PD"
        except np.linalg.LinAlgError:
            pass
    return lower, "not certified"


def main():
    t = process_time()
    orbit = Orbits()
    a, b, den = frozen()
    assert np.array_equal(a, a[similitude(orbit, 4)])
    assert np.array_equal(b, b[similitude(orbit, 4)])
    line = Line(orbit)
    cache = {}
    for r in (6, 5, 4):
        s = 6-r
        # Translation shifts the linear charge by (r-s)t, which is invertible.
        for (lin, quad), basis in sorted(rows(r, s).items()):
            if lin:
                continue
            mat = np.empty((len(basis), len(basis)), dtype=object)
            for i, ri in enumerate(basis):
                for j, rj in enumerate(basis[:i+1]):
                    k = key(ri, rj)
                    if k not in cache:
                        cache[k] = scaled_center(*exact_value(line.row(*k), a, b), den)
                    mat[i, j] = mat[j, i] = cache[k]
            eig, status = cert_block(mat)
            print(f"({r},{s}) charge=(0,{quad}) order={len(basis)} float_min={eig:.9g}"
                  f" {status}; entries={len(cache)} CPU={process_time()-t:.3f}s", flush=True)


if __name__ == "__main__":
    main()

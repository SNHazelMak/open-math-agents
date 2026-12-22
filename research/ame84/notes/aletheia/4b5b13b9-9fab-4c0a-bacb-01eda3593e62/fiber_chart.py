"""Exact restricted complex chart: independent weights on 128 high-bit fibers.

The input file supplies graph encodings and local Paulis, not the conclusion.
No SDP. Indices are little-endian in the two-cycle order of transport_verify.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import os

for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

import numpy as np

TV = (Path(__file__).resolve().parents[2] / "qed" / "twisted-44-nogo-96644ba6"
      / "L3" / "transport_verify_r1.py")
spec = spec_from_file_location("transport_verify", TV)
tv = module_from_spec(spec)
spec.loader.exec_module(tv)
E = [i for i in range(256) if i.bit_count() % 2 == 0]
S = set(range(128))
I = np.arange(65536, dtype=np.int32)
COUNT = np.array([i.bit_count() for i in range(65536)], dtype=np.int32)
WT = COUNT[(I | (I >> 1)) & 0x5555]


def data(code):
    rows = tv.matrix(code)
    ga, gb, ha, hb, _, _ = tv.twist(rows, tv.graph_phases(rows), 3)
    x = [(ga if j < 4 else gb) << (2*j) for j in range(8)]
    z = [(ha if j < 4 else hb) << (2*j) for j in range(8)]
    ax = sum(((COUNT[I & r] % 2) << j) for j, r in enumerate(rows))
    delta = sum((COUNT[(I & z[j]) ^ (ax & x[j])] % 2) << j for j in range(8))
    image = np.unique(delta).tolist()
    assert set(image) <= set(E)
    if image != E:
        return None, [], {}
    # On projection to the all-plus block only graph stabilizers with delta=0
    # survive. Outside physical sites 0,1 (cycle positions 0,4) they must be I or D.
    support = np.zeros_like(I)
    for j in range(8):
        mask = 3 << (2*j)
        local_nontriv = (((I | ax) & mask) != 0)
        local_not_d = ((((I ^ x[j]) | (ax ^ z[j])) & mask) != 0)
        support |= (local_nontriv & local_not_d).astype(np.int32) << j
    restriction = support[delta == 0]
    assert np.count_nonzero(restriction == 0) == 2
    assert np.count_nonzero((restriction & ~17) == 0) == 2
    forbidden = {t: set() for t in E}
    diagonal = []
    low = []
    for s in range(128):
        u = sum(x[j] for j in range(7) if s >> j & 1)
        v = sum(z[j] for j in range(7) if s >> j & 1)
        # Z_high(s) times a graph stabilizer; labels only, phases immaterial.
        assert (u == 0 and v == 0) or ax[u] != v
        weight = WT[(I ^ u) | (ax ^ v)]
        good = (0 < weight) & (weight <= 4)
        if s == 0:
            diagonal = I[good & (delta == 0)].tolist()
            low = Counter(delta[good].tolist())
        for t in np.unique(delta[good]).tolist():
            forbidden[t].add(s)
    assert forbidden[0].issuperset(S - {0})
    return forbidden, diagonal, low


def translations(f):
    rel = {}
    for t in E[1:]:
        ok = S - f[t]
        assert ok
        if len(ok) > 64:
            continue
        for h in E[1:]:
            vals = {(-1)**((h & s).bit_count()) for s in ok}
            if len(vals) == 1:
                rel[t, h] = vals.pop()
    return rel


def negative_cycle(rel):
    # a_j a_{j+z} = sign * a_{j+t} a_{j+t+z} after clearing two duals.
    by_z = defaultdict(list)
    for (t, h), sign in rel.items():
        by_z[t ^ h].append((t, sign))
    for z, edges in sorted(by_z.items()):
        queue = deque([(0, 1, [])])
        seen = {(0, 1)}
        while queue:
            x, c, path = queue.popleft()
            for t, sign in edges:
                y = min(x ^ t, x ^ t ^ z)
                new = path + [(t, t ^ z, sign)]
                if y == 0 and c * sign == -1:
                    return z, new
                key = (y, c * sign)
                if key not in seen:
                    seen.add(key)
                    queue.append((*key, new))
    raise AssertionError("no negative cycle")


def two_pair(f, rel):
    # m(k,q) = sum_i a_i a_{i+k} b_{i+q} b_{i+k+q}; q and q+k coincide.
    def node(k, q):
        return k, min(q, k ^ q)

    vertices = {node(k, q) for k in E for q in E}
    assert len(vertices) == 8256
    links = defaultdict(list)

    def edge(a, b, sign):
        links[a].append((b, sign))
        links[b].append((a, sign))

    for k in E:
        edge(node(k, 0), node(0, 0), 1)
        for (q, h), sign in rel.items():
            edge(node(k, q), node(k ^ h, q), sign)

    # Solve the sparse binomials exactly. Unbalanced components are zero.
    roots, signs, killed = {}, {}, set()
    for v in sorted(vertices):
        if v in roots:
            continue
        roots[v], signs[v] = v, 1
        queue = [v]
        while queue:
            a = queue.pop()
            for b, s in links[a]:
                c = s * signs[a]
                if b in roots:
                    if c != signs[b]:
                        killed.add(v)
                else:
                    roots[b], signs[b] = v, c
                    queue.append(b)
    rank0 = len(vertices) - len(set(roots.values()) - killed)

    # Complete translation- and XOR-invariant block by reducing all Fourier squares.
    pivots = {}
    for q in E[1:]:
        for s in sorted(f[q]):
            row = defaultdict(int)
            for k in E:
                v = node(k, q)
                if roots[v] not in killed:
                    row[roots[v]] += signs[v] * (-1)**((k & s).bit_count())
            row = {a: Fraction(b) for a, b in row.items() if b}
            while row:
                a = max(row)
                c = row[a]
                if a not in pivots:
                    pivots[a] = {i: t / c for i, t in row.items()}
                    break
                for i, t in pivots[a].items():
                    u = row.get(i, 0) - c*t
                    if u:
                        row[i] = u
                    else:
                        row.pop(i, None)
    target = (0, 0)
    assert roots[target] == target
    covered = target in killed or target in pivots
    return rank0, rank0 + len(pivots), int(not covered)


def main():
    cases = {(k,): v for k, v in tv.SINGLES.items()} | tv.PAIRS
    for tag, code in cases.items():
        f, diagonal, low = data(code)
        if f is None:
            print("+".join(tag), "missing high fibers; diagonal contradiction")
            continue
        print("+".join(tag), "weight histogram", sorted(
            Counter(t.bit_count() for t in low.elements()).items()))
        if diagonal:
            print("one-pair contradiction: stabilizer shift", diagonal[0])
            continue
        rel = translations(f)
        z, walk = negative_cycle(rel)
        x, sign = 0, 1
        for t, h, c in walk:
            assert t ^ h == z and all((-1)**((s & h).bit_count()) == c for s in S - f[t])
            x ^= t
            sign *= c
        assert x in (0, z) and sign == -1
        print("one-pair rank / 16384, b deficit:", sum(map(len, f.values())), 1)
        print("two-pair binomial rank, total rank / 8256, b^2 deficit:", *two_pair(f, rel))
        print("three-pair z, (t,h,sign) cycle:", z, walk, flush=True)


if __name__ == "__main__":
    main()

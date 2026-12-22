"""Canonical four-dimensional subcodes and their distance-five coset graphs."""
from itertools import permutations
from collections import Counter
import hashlib
import numpy as np
from strategies.r6s2 import Geo


def catalogue(after=()):
    geo = Geo(2, 4, 2)
    basis = np.asarray(list(permutations(range(1, 16), 4)), dtype=np.uint8)
    images = np.zeros((len(basis), 16), np.uint8)
    for i in range(1, 16):
        images[:, i] = images[:, i & (i-1)] ^ basis[:, (i & -i).bit_length()-1]
    images = images[(images[:, 1:] != 0).all(axis=1)]
    assert len(images) == 20160
    # Highest rank first; sets of group elements are packed into Python ints.
    keys = geo.keys[::-1]
    decode = np.zeros(65536, np.int16)
    for i, key in enumerate(keys):
        decode[sum(1 << v for v in key)] = i
    perm = np.array([decode[(1 << images[:, key].astype(np.int32)).sum(axis=1)]
                     for key in keys])
    def pack(a):
        return int.from_bytes(np.packbits(a).tobytes(), 'big')
    less = [[pack(row < j) for row in perm] for j in range(len(keys))]
    equal = [[pack(row == j) for row in perm] for j in range(len(keys))]

    def canonical(seq):
        # At a tied prefix, all maps under consideration use precisely the
        # specified multiplicities. Match distinct sites, not individual copies.
        groups = Counter(seq)
        used_maps = dict.fromkeys(groups, 0)
        active = (1 << len(images))-1
        used = 0
        for j, multiplicity in groups.items():
            tied = 0
            for i, m in groups.items():
                if active & less[j][i] & ~used_maps[i]:
                    return False
                if m > multiplicity and active & equal[j][i]:
                    return False
                if m == multiplicity:
                    tied |= equal[j][i]
            active &= tied
            used += multiplicity
            if used == len(seq):
                break
            for i in groups:
                used_maps[i] |= equal[j][i]
        return True

    inc = geo.inc[::-1].astype(np.int16)
    def rec(seq, loads):
        if len(seq) == 8:
            rows = np.zeros((4, 16), dtype=np.int64)
            for i, s in enumerate(seq):
                b = geo.bases[-1-s]
                rows[:, 2*i:2*i+len(b)] = b.T
            yield seq, (rows @ (1 << np.arange(16))).tolist()
            return
        for j in range(seq[-1] if seq else 0, len(keys)):
            nxt = loads + inc[j]
            if nxt.max() > 3 or nxt.sum() + (7-len(seq))*int(inc[j].sum()) > 45:
                continue
            new = seq+(j,)
            if after and (new < after[:len(new)] or new == after):
                continue
            if canonical(new):
                yield from rec(new, nxt)
    yield from rec((), np.zeros(15, np.int16))


def graph(rows, span, weight, words):
    code = span(rows)
    assert weight[code[1:]].min() >= 5
    # Choose a linear complement by removing echelon pivot bits.
    piv = {int(x).bit_length()-1 for x in code[1:]}
    reps = words[words & sum(1 << i for i in piv) == 0]
    assert len(reps) == 4096
    good = (weight[reps[:, None] ^ code] >= 5).all(axis=1)
    v = np.flatnonzero(good)
    adj = good[v[:, None] ^ v]
    edges = int(adj.sum())//2
    # A required seven-clique must survive 6-core peeling.
    while len(v):
        keep = adj.sum(axis=1) >= 6
        if keep.all():
            break
        v = v[keep]
        adj = adj[keep][:, keep]
    bit = [int.from_bytes(row.tobytes(), "little")
           for row in np.packbits(adj, axis=1, bitorder="little")]
    def cliques(pool, need, chosen):
        if not need:
            yield chosen
            return
        while pool.bit_count() >= need:
            lsb = pool & -pool
            i = lsb.bit_length()-1
            pool ^= lsb
            yield from cliques(pool & bit[i], need-1, chosen+[int(reps[v[i]])])
    return int(good.sum()), edges, len(v), cliques((1 << len(v))-1, 7, [])


def classify(span, weight, words, log, after=()):
    digest = hashlib.sha256()
    total = survivors = 0
    for seq, rows in catalogue(after):
        total += 1
        n, m, core, cliques = graph(rows, span, weight, words)
        found = 0
        for clique in cliques:
            found += 1
            survivors += 1
            log(six_witness=clique, rows=rows)
            yield rows, clique
        digest.update(bytes(seq))
        log(six_frame=total, seq=seq, rows=rows, vertices=n, edges=m, core=core, cliques=found)
        yield rows, None
    log(six_done=total, after=after, survivors=survivors, sha256=digest.hexdigest())

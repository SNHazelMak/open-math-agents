"""Reconstruct physical supports and check spectra without importing team code."""
from collections import Counter
from itertools import combinations
import json
import random

import numpy as np

from check_census import CENSUS, SUB, rows, table


def physical(conf):
    cols = [v for i in conf for v in (list(SUB[i][1:])+[0, 0])[:2]]
    syndrome = table(cols[:6])
    assert len(set(syndrome)) == 64
    correction = {s: i for i, s in enumerate(syndrome)}
    return table((1 << j) ^ correction[cols[j]] for j in range(15, 5, -1))


def planes(words, n):
    w = np.array(words, dtype=np.int64)
    assert len(set(words)) == len(words) and words[0] == 0
    out = {}
    for t in combinations(range(n), n//2):
        mask = sum(3 << (2*i) for i in t)
        p = tuple(map(int, np.flatnonzero((w & ~mask) == 0)[1:]))
        assert len(p) == 3 and p[0] ^ p[1] == p[2]
        out[sum(1 << i for i in t)] = p
    return out


def freq_masks(n):
    return [int.from_bytes(np.packbits(
        [(i & e).bit_count() % 2 for i in range(n)], bitorder="little").tobytes(), "little")
            for e in range(n)]


def initial(planes, nsites, ones):
    N = len(ones)
    full = (1 << N) - 1
    a = [full]*N
    diag = full
    for t, p in planes.items():
        b, c, _ = planes[((1 << nsites) - 1) ^ t]
        permitted = ones[b] | ones[c]
        diag &= permitted
        for d in p:
            a[d] &= permitted
    return a, diag


def generate(a, ones, keep=False):
    full = (1 << len(a)) - 1
    # Synchronous sweeps; test translation parity on the sets themselves.
    while True:
        todo = a.copy()
        for d, s in enumerate(a):
            if not d or s == full:
                continue
            if not s:
                return d
            for e in range(1, len(a)):
                hits = ones[e] & s
                if not hits or hits == s:
                    todo[e] &= ones[d] if hits else full ^ ones[d]
        if todo == a:
            return a if keep else None
        a = todo


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    rs = {r["key"]: r for r in rows()}
    lines = (CENSUS / "spectral_witnesses.jsonl").read_text().splitlines()
    ws = {w["key"]: w["cert"] for w in map(json.loads, lines)}
    assert rs.keys() == ws.keys() and len(lines) == len(ws) == 1579
    ones = freq_masks(1024)
    sample = set(random.Random(840612).sample(sorted(rs), 20))
    hist = Counter()
    results = {}
    for k, row in rs.items():
        w = physical(row["conf"])
        p = planes(w, 8)
        a, diag = initial(p, 8, ones)
        assert diag == 0
        cert = ws[k]
        if cert:
            for d, e, s in cert["steps"]:
                assert 0 < d < 1024 and 0 < e < 1024 and s in (0, 1)
                assert a[d] & (ones[e] if not s else ~ones[e]) == 0
                a[e] &= ones[d] if s else ~ones[d]
            assert 0 < cert["empty"] < 1024 and not a[cert["empty"]]
            hist[len(cert["steps"])] += 1
        if k in sample:
            # Change basis as well as implementation; do not pass saved steps.
            a, _ = initial(planes([w[int(f"{x:010b}"[::-1], 2)] for x in range(1024)], 8), 8, ones)
            results[k] = generate(a, ones)
            assert (results[k] is not None) == bool(cert)
    print("Nonconstant squared-modulus modes absent on", len(rs), "supports")
    print("Replayed Fourier witnesses:", sum(hist.values()), "step counts:", sorted(hist.items()))
    print("Independent sample (seed 840612; key: empty derivative in new basis, None = undecided):")
    print(json.dumps(results, sort_keys=True))


if __name__ == "__main__":
    main()

"""Exact projector-row tests. Run with the supplied Python, -B and no -O."""
import gzip
import json
import os
import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path

for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[var] = "1"
HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / "882ce4b8-508f-4f13-a6be-705e65039ac0"
GRAM = HERE.parent / "a777450f-008e-4a32-9cbb-76330ceb9589"
sys.path.insert(0, str(PRIOR))
import cert_verify as cv


def cut_traces():
    with gzip.open(PRIOR / "extended_primal.json.gz", "rt") as f:
        packet = json.load(f)
    a, den, _, (hs, hi, cells, *_) = cv.decode_primal(packet["primal"])
    # Keep the actual oriented support mask. The two orientations of a cell
    # need not have the same mask, even though their per-label numbers agree.
    ordered = list(product(range(16), repeat=4))
    data = [a[hi[tuple(u.count(i) for i in range(16))]] for u in ordered]
    for _ in range(4):
        rows = [Counter() for _ in range(4)]
        for i, cell in enumerate(cells):
            for x, y in cell:
                rows[2*bool(x) + bool(y)][i] += 1
        out = []
        for offset in range(0, len(data), 16):
            out.extend(sum(n*data[offset+i] for i, n in row.items()) for row in rows)
        # Move the output support digit to the slow end for the next pair.
        data = [out[4*k+r] for r in range(4) for k in range(len(out)//4)]
    mass = {}
    for digits, value in zip(product(range(4), repeat=4), data, strict=True):
        mask = sum((bool(d&2) << i) | ((d&1) << j)
                   for d,(i,j) in zip(digits, cv.PAIRS, strict=True))
        mass[mask] = value
    assert len(mass) == 256
    table = Counter()
    for cut in range(256):
        k = cut.bit_count()
        val = Q(sum(x for s,x in mass.items() if not (s & ~cut)), den)
        lam = 4**(k - min(k, 8-k))
        assert val == lam
        table[k, val] += 1
    print("All 256 identity-output rows, (size, normalized mass): multiplicity",
          {(k, int(v)): n for (k,v),n in sorted(table.items())})


def companion():
    sys.path.insert(0, str(GRAM))
    import signed_section as ss
    import numpy as np
    cls, weights, _ = ss.build()
    packet = json.loads(gzip.decompress((PRIOR / "extended_primal.json.gz").read_bytes()))
    nums = np.array(list(map(int, packet["p_num"])), np.int64)
    means = ss.physical_readouts("L", nums, *cv.sector())
    ids = ss.ids_for([0,2,4,6], [0,2,4,6,9,11,13,15])
    pivot, margin, active, pairs, negatives = ss.certificate(
        ids, cls, weights, means, 4*int(packet["p_den"]))
    N = 65536
    reduced = margin - Q(len(ids)-1, N-1)
    assert pivot > Q(171,500) and reduced > Q(367,1000)
    print("Signed J quotient rows/active/pairs/negatives:",len(ids),active,pairs,negatives)
    print("Companion exact lower bound after all translated-cut aggregate columns:",reduced)
    spans = json.loads((GRAM / "packing.json").read_text())
    for gens, weight in spans:
        assert Q(weight) > 0 and 1 <= (N >> len(gens)) <= N
    assert sum(Q(w) for _,w in spans) == 1
    print("Large unsigned H atom non-anchor coset counts:",
          dict(sorted(Counter((N >> len(gens))-1 for gens,_ in spans).items())))


def unsectored():
    sys.path.insert(0, str(GRAM))
    import control
    control.gamma()
    N, d = 65536, 4
    h = []
    for k in range(9):
        h.append(d**(k-min(k,8-k)) - sum(comb(k,i)*h[i] for i in range(k)))
    assert all(v >= 0 for v in h)
    a = [Q(v, 15**k) for k,v in enumerate(h)]
    for k in (5,6,7,8):
        for t in range(8-k+1):
            val = sum(comb(k,j)*15**j*a[t+j] for j in range(k+1))
            assert val == Q(16**k,N)
    print("Unrestricted common extension: diagonal M, B only nonzero at w=0;",
          "all raw and translated projector rows pass. h:", h)
    # The five-site AME(7,2) parity certificate, in grouped Gram entries.
    single4 = 2-1
    mixed4 = 5*single4
    single5 = 8-1-mixed4
    pair55 = single5*single5
    parity55 = single5 + mixed4*single5
    assert (pair55,parity55) == (4,12)
    shadow = sum((-1)**j*comb(8,j)*Q(1,3**min(j,8-j)) for j in range(9))
    assert shadow == -Q(32,81)
    print("AME(7,2) five-site sum Gamma[wt5,wt5]:",pair55,"versus",parity55)
    print("AME(8,3) unnormalized all-antisymmetric shadow:",shadow)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    cut_traces()
    companion()
    unsectored()
    print("PASS")

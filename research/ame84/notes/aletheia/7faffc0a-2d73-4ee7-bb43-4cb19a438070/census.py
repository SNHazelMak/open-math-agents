"""Burnside counts for true repeated on-site Clifford maps and half exchange."""
from itertools import product
from pathlib import Path
import os
import sys

for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "qed" / "l3-certified-53689d8c" / "C3"))
from row_barrier_gpt62astra_r2 import frames

# Local convention used by the imported frames: bit 1 is the high qubit,
# hence D is nibble 8. Count in each half rather than enumerate full labels.
D = 8
FS = np.array([f for f in frames() if f[D] == D], dtype=np.uint8)
assert len(FS) == 48
H0 = np.arange(65536, dtype=np.uint32)
ZZ = np.stack([(H0 >> (4*j)) & 15 for j in range(4)], axis=1).astype(np.uint8)
PAR = ((np.bitwise_xor.reduce(ZZ, axis=1) & 2) != 0).astype(np.uint8)
DIFF = ZZ[:, :2] ^ ZZ[:, 2:]
H = [np.all(DIFF == h, axis=1) for h in (0, D)]


def main():
    # t has 6 strata: full half with parity 0,1; each of two section
    # displacements with parity 0,1. Universal sector-independent counts.
    P = [tuple((a + (-1 if r else 1)*i) % 4 for i in range(4))
         for r, a in product(range(2), range(4))]
    elems = [(r, f) for r in range(8) for f in range(48)]
    bits = np.stack([PAR == k for k in (0, 1)]
                    + [(PAR == k) & m for m in H for k in (0, 1)])
    fixed = np.empty((8, 48, 2, 6), int)
    for r, f in elems:
        z = ZZ ^ FS[f][ZZ[:, P[r]]]
        for e in range(2):
            fixed[r, f, e] = bits[:, (z == e*D).all(axis=1)].sum(axis=1)
    result = {k: [0, 0] for k in ("global", "section")}
    numb = 0

    def add(n0, n1, multiple=1):
        nonlocal numb
        numb += multiple
        for k, n in zip(result, (n0, n1)):
            result[k][0] += multiple*n
            result[k][1] += multiple*n*n

    for r in range(2):
        # No exchange: both four-cycle permutations have the same orientation.
        vals = fixed[4*r:4*r+4].reshape(192, 2, 6)
        ty, counts = np.unique(vals, axis=0, return_counts=True)
        for u, nu in zip(ty, counts):
            for v, nv in zip(ty, counts):
                p = (u*v).sum(axis=0)
                add(int(p[:2].sum())//2, int(p[2:].sum())//2, int(nu*nv))
        # With exchange the second half is determined by the first, the
        # e translations cancel after squaring, and total parity is even.
        # Each composed positive-rotation half element occurs 192 times.
        for u in fixed[:4].reshape(192, 2, 6):
            add(int(u[0, :2].sum()), int(u[0, 2:].sum()), 192)
    assert numb == 147456
    print("group normal-form count", numb, "(a kernel on a representation is harmless)")
    for k, totals in result.items():
        assert all(t % numb == 0 for t in totals)
        print(k, "unsigned label and ordered-pair orbits", *(t//numb for t in totals))
    print("H identity quotient rows", sum(m.sum()**2 for m in H)//2)
    print("full identity quotient rows", 2**30)


if __name__ == "__main__":
    main()

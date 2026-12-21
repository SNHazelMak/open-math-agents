"""Random-access global coefficient projector (Gaussian integer numerator).

Physical labels are packed x | (z << 16); low then high qubit at each site.
Also census the replica and scalar-moment cones after the repeated-Pauli twirl.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

N = 65536


def pi(t):
    return ((t & 0x3f3f) << 2) | ((t & 0xc0c0) >> 6)


def rotate(t, n):
    for _ in range(n % 4):
        t = pi(t)
    return t


Z = [0]
for _ in range(7):
    Z.append(0x0202 ^ pi(Z[-1]))
assert Z[4] == 0xaaaa


@lru_cache(None)
def cycles(k):
    missing = (1 << 16)-1
    result = []
    while missing:
        b = missing & -missing
        out = []
        while b & missing:
            missing ^= b
            out.append(b)
            b = rotate(b, k)
        result.append(out)
    return result


def trace(w, k):
    k %= 8
    x, z = w & 65535, w >> 16
    zz = z ^ Z[k]
    r = 0
    for cyc in cycles(k % 4):
        val = check = 0
        for b in cyc:
            val ^= int(bool(x & b))
            check ^= int(bool(zz & b))
            if val:
                r |= b
        if val or check:
            return 0
    assert r == (rotate(r,k) ^ x)
    # All Gaussian integers here are below 2^53 and sums use exact binary64
    # integer components; the verifier below uses a direct independent trace.
    return ((1j)**((x & z).bit_count() % 4)
            * (-1)**((rotate(r,k) & zz).bit_count() % 2) * (1 << len(cycles(k % 4))))


def projector_num(u, v):
    """Return 64*N*L[u,v] exactly; the map acts on *raw*, unquotiented columns."""
    xu, zu = u & 65535, u >> 16
    xv, zv = v & 65535, v >> 16
    y = (xu & zu).bit_count() + (xv & zv).bit_count()
    value = 0
    for a in range(8):
        x, z = rotate(xv, a), rotate(zv, a)
        w = (xu ^ x) | ((zu ^ z) << 16)
        exponent = y-((xu ^ x) & (zu ^ z)).bit_count()+2*((zu ^ Z[a]) & x).bit_count()
        for b in range(8):
            value += (1j)**((a+b+exponent) % 4)*trace(w, a+b)
    assert value.imag == 0 and value.real == int(value.real)
    return int(value.real)


def repeated(v):
    a, b = v & 15, v >> 4
    x = (a & 3)*85 + ((b & 3)*85 << 8)
    z = (a >> 2)*85 + ((b >> 2)*85 << 8)
    return x | (z << 16)


def cones():
    # [candidate,D_A D_B]=0 on the two repeated local Paulis.
    ns = [i for i in range(256) if not ((i ^ (i >> 4)) & 2)]
    bas, group = [], [0]
    for i in ns:
        if i not in group:
            bas.append(i)
            group += [u ^ i for u in group]
    assert len(group) == 128
    tr = [sum(1j**k*trace(repeated(i), k) for k in range(8))/8 for i in group]
    ds = []
    for j in range(128):
        d = sum((-1)**((i&j).bit_count())*t for i,t in enumerate(tr))/128
        assert d.imag == 0 and 0 <= d.real == int(d.real)
        ds.append(int(d.real))
    assert sum(ds)==8192 and projector_num(0,0) == 64*8192
    hm = [sum(ds[i]*ds[i^j] for i in range(128)) for j in range(128)]
    sy = [(sum(ds) if not j else 0)+m for j,m in enumerate(hm)]
    assert all(not x%2 for x in sy)
    print("V repeated-Pauli character dimensions", sorted(Counter(ds).items()))
    print("Herm(V) real scalar M cone dimensions", sorted(Counter(hm).items()))
    print("symmetric two-copy complex Omega cone dimensions", sorted(Counter(s//2 for s in sy).items()))
    assert sum(hm) == 8192**2 and sum(sy)//2 == 8192*8193//2


def check():
    # Direct Hilbert-space trace independent of the cycle contraction.
    import os
    for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[k] = "1"
    import numpy as np
    i = np.arange(65536)
    bit = np.array([a.bit_count() % 2 for a in range(65536)])
    rng = Random(77423)
    s = 0
    for k in range(8):
        for _ in range(5):
            t = rng.randrange(65536)
            x = t ^ rotate(t, k)
            j = rng.randrange(65536)
            z = (j ^ rotate(j, k)) ^ Z[k]
            w = x+(z << 16)
            v = rotate(i, k)
            true = 1j**((x & z).bit_count()%4)*sum((-1)**bit[v[v^x == i] & (z ^ Z[k])])
            assert true == trace(w,k)
            s += true != 0
    for _ in range(30):
        u, v = rng.randrange(2**32), rng.randrange(2**32)
        for a,b in ((u,u), (u,v), (u,u ^ (0xaaaa<<16))):
            assert projector_num(a,b) == projector_num(b,a)
    assert s == 40
    print("40 nonzero direct Pauli/turn traces and 90 Hermitian projector-entry tests pass")


if __name__ == "__main__":
    cones()
    check()

"""Find cyclic binary graph examples; bit-sliced determinant over GF(2)."""
from itertools import product
import numpy as np
from transport_graphs_r1 import REPS, LABELS


def graph(bits):
    a = [[0 for _ in range(16)] for _ in range(16)]
    def set_edge(i, j, x):
        a[i][j] = a[j][i] = x
    for k in range(2):
        for i in range(4):
            for p,q in product(range(2),repeat=2):
                set_edge(8*k+2*i+p,8*k+2*((i+1)%4)+q,bits[7*k+2*p+q])
                set_edge(8*k+2*i+p,8*k+2*((i+2)%4)+q,bits[7*k+4+p+q])
    for i, d, p, q in product(range(4), range(4), range(2), range(2)):
        set_edge(2*i+p,8+2*((i+d)%4)+q,bits[14+4*d+2*p+q])
    return a


def det(a, cut):
    C = [2*LABELS.index(int(i))+p for i in cut for p in (0,1)]
    cols = sorted(set(range(16))-set(C))
    dp = [-1]
    for m in range(1,256):
        row = a[C[m.bit_count()-1]]
        s = 0
        b = m
        while b:
            bit = b & -b
            x = row[cols[bit.bit_length()-1]]
            if isinstance(dp[m^bit], int) and dp[m^bit] == -1:
                s ^= x
            else:
                s = s ^ (dp[m^bit] & x)
            b ^= bit
        dp.append(s)
    return dp[-1]


def search():
    rng = np.random.default_rng(20261212)
    found = {}
    stop = 32
    for batch in range(stop):
        v = rng.bit_generator.random_raw((30, 2048))
        A = graph(v)
        ds = [det(A, c) for c in REPS]
        # g and h use dot product in F2^2, so the trace parity may be odd
        # precisely when one of the opposite-pair matrices has nonzero diagonal.
        eligible = v[4] | v[6] | v[11] | v[13]
        for i in range(1,len(ds)):
            if i in found:
                continue
            single = eligible & ~ds[i]
            for j,d in enumerate(ds):
                if j!=i:
                    single &= d
            nz = np.flatnonzero(single)
            if len(nz):
                j = nz[0]
                word = int(single[j])
                k = (word & -word).bit_length()-1
                bits = [(int(x[j])>>k)&1 for x in v]
                assert [bool(det(graph(bits), c)) for c in REPS] == [t!=i for t in range(len(ds))]
                print("sole bad orbit", REPS[i], "binary graph", ''.join(map(str,bits)), flush=True)
                found[i] = True
        if len(found)==12:
            break
    print("batches",batch+1,"sampled",(batch+1)*2048*64,"found",len(found))


if __name__ == '__main__':
    search()

"""Independent I0 verifier. Normalize inter-cycle edges and pivot bit planes.

Bit k encodes a choice of the *intra*-cycle data; no import from the search.
"""
from collections import Counter
from itertools import combinations


A, B = (0, 4, 2, 6), (1, 3, 7, 5)
TESTS = ("0246", "0127", "0235", "0134", "0367", "0123",
         "0124", "0126", "0135", "0147", "0236", "0136", "0145")
WIDTH = 1 << 14
ONES = (1 << WIDTH) - 1
PLANES = [int.from_bytes(bytes(sum(bool((8*i+j) & (1<<k))<<j for j in range(8))
                               for i in range(WIDTH//8)), "little") for k in range(14)]
DIAG = PLANES[4] | PLANES[6] | PLANES[11] | PLANES[13]


def graph(edges, local, one):
    a = [[0]*16 for _ in range(16)]
    def setbit(x,y,b):
        a[x][y] = a[y][x] = b
    for r in range(4):
        for i in range(2):
            for j in range(2):
                for s in range(4):
                    e = edges[(s-r)%4]>>(2*i+j)&1
                    setbit(2*A[r]+i,2*B[s]+j,one if e else 0)
                for off, sites in [(0,A),(7,B)]:
                    setbit(2*sites[r]+i,2*sites[(r+1)%4]+j,local[off+2*i+j])
                    setbit(2*sites[r]+i,2*sites[(r+2)%4]+j,local[off+4+i+j])
    return a


def full_rank(a,t,one):
    sites = set(map(int,t))
    M = [[a[i][j] for j in range(16) if j//2 not in sites]
         for i in range(16) if i//2 in sites]
    live = one
    for k in range(8):
        row = M[k]
        for other in M[k+1:]:
            gain = other[k] & ~row[k]
            if gain:
                # Row addition conditional on the corresponding lane's missing pivot.
                for j in range(k,8):
                    row[j] ^= gain & other[j]
        live &= row[k]
        if not live: break
        for other in M[k+1:]:
            gain = other[k]
            if gain:
                for j in range(k+1,8):
                    other[j] ^= gain & row[j]
    return live


def controls():
    # p(a),q(a) in increasing degree. Check the smaller Bezout identity by convolution.
    coef = [0]*7
    for f,g in [([0,-29,0,5],[0,-1,0,1]),([4,0,-5],[1,0,-6,0,1])]:
        for i,c in enumerate(f):
            for j,d in enumerate(g):
                coef[i+j] += c*d
    assert coef == [4,0,0,0,0,0,0]
    bit = list(map(int,"000001100001010001110101101101"))
    edges = [sum(b << j for j,b in enumerate(bit[14+4*i:18+4*i])) for i in range(4)]
    a = graph(edges,bit[:14],1)
    fail = [s for c in combinations(range(1,8),3)
            if not full_rank(a,s:="0"+"".join(map(str,c)),1)]
    assert fail==["0127"]
    # Check the literal -i eigenvalue in the locally equivalent Hermitian Pauli gauge.
    # Here integer bit packing is physical-site order, not cycle order.
    rows = [sum(b<<i for i,b in enumerate(r)) for r in a]
    def rot(x):
        return sum((x >> (2*s) & 3) << (2*cycle[(j+1)%4]) for cycle in (A,B)
                   for j,s in enumerate(cycle))
    def reorder(x):
        return sum((x >> (2*j) & 3) << (2*s) for j,s in enumerate(A+B))
    v,g,h = map(reorder,(13076,0x0101,0x0300))
    def phase(x):
        return ((x&v).bit_count() + sum((row&x&((1<<j)-1)).bit_count()
                                        for j,row in enumerate(rows) if x>>j&1)) % 2
    sign = list(map(phase,range(1<<16)))
    for x in range(1<<16):
        y = rot(x)
        assert (1+2*((y&h).bit_count()+sign[x]-sign[y^g]))%4==3
    print("Controls: four-qubit Bezout constant 4; literal-character graph flat on 34/35, sole fail 0127")


def verify():
    tally = Counter()
    extras = Counter()
    best = None
    for v in range(4096):
        c = [v >> j & 15 for j in (0,4,8)]
        # Sum of the four 2-by-2 cross blocks = identity (nibble 9).
        a = graph(c+[9^c[0]^c[1]^c[2]], PLANES, ONES)
        alive = ONES
        for t in TESTS[:11]:
            alive &= full_rank(a,t,ONES)
            tally[t] += alive.bit_count()
            if not alive: break
        if alive:
            assert alive & DIAG == 0
            x,y = (full_rank(a,t,ONES) for t in TESTS[11:])
            for b,d in [(0,0),(0,1),(1,0),(1,1)]:
                pool = alive & (x if b else ~x) & (y if d else ~y)
                extras[b,d]+=pool.bit_count()
            if best is None:
                best = (c+[9^c[0]^c[1]^c[2]],(alive&-alive).bit_length()-1)
    print("Normalized cross configurations",4096,"x intra configurations",WIDTH)
    print("Recovering all graphs with multiplicity 6:")
    for t in TESTS[:11]: print(t,6*tally[t])
    assert 6*tally[TESTS[10]]==3456
    print("Extras 0136,0145 invertible among passing I0:",{k:6*s for k,s in sorted(extras.items())})
    print("Normalized passing graph example (cross nibbles, intra data)",best)
    print("PASS: every I0-passing graph has both opposite blocks alternating")
    # Construct a +1-character control on the first passing flatness pattern.
    edges,hf = best
    a = graph(edges,[(hf>>j)&1 for j in range(14)],1)
    rows = [sum(b<<i for i,b in enumerate(r)) for r in a]
    def rot(x):
        return sum((x >> (2*s) & 3) << (2*cycle[(j+1)%4]) for cycle in (A,B)
                   for j,s in enumerate(cycle))
    g = (1<<(2*A[0]))|(1<<(2*B[0]))
    z = sum(((r&g).bit_count()%2)<<j for j,r in enumerate(rows))
    h = (z^rot(z)^rot(rot(z))^rot(rot(rot(z)))) & ((3<<(2*A[0]))|(3<<(2*B[0])))
    v = next(x for x in range(1<<16) if x^rot(x)==h^z)
    phase = [((x&v).bit_count()+sum((r&x&((1<<j)-1)).bit_count()
                                    for j,r in enumerate(rows) if x>>j&1))%2 for x in range(1<<16)]
    base = sum(((g&h)>>(2*s)&3).bit_count()%2 for s in (A[0],B[0]))
    adjust = (2*(phase[g]-phase[0])-base)%4
    assert adjust in (0,2)
    for x in range(1<<16):
        y = rot(x)
        assert (adjust+base+2*((h&y).bit_count()+phase[x]-phase[y^g]))%4==0
    assert all(full_rank(a,t,1) for t in TESTS[:11])
    print("+1-character I0 graph control (physical bit-pair order):",
          "g,h,v,optional sign exponent",g,h,v,adjust)


if __name__ == "__main__":
    controls()
    verify()

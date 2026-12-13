"""Verify twelve partial witnesses with binary ranks and literal fourth-root phases.

Independent of the searches: standard library only. Indices below are bit
pairs in the cycle order LABELS, least significant pair first.
"""
from itertools import combinations, product

LABELS = (0, 4, 2, 6, 1, 3, 7, 5)
TESTS = ('0123', '0124', '0126', '0127', '0134', '0135', '0136',
         '0145', '0147', '0235', '0236', '0367')
SINGLES = {
    '0123': '000100010100110110010011011001',
    '0124': '101001011001110011001000101010',
    '0126': '101001011011000110101000101001',
    '0127': '000001100001010001110101101101',
    '0135': '010100110111101000110010111000',
    '0147': '101111011000000101101110011001',
    '0235': '011001001101000000101100000110',
    '0236': '101001011100110100000000111001',
}
PAIRS = {
    ('0134','0145'): '01011022',
    ('0145','0367'): '01010221',
    ('0134','0136'): '01011220',
    ('0136','0367'): '01010122',
}


def times(a,b):
    p = (a if b&1 else 0) ^ (a<<1 if b&2 else 0)
    return p ^ (7 if p&4 else 0)


def matrix(code):
    v = list(map(int, code))
    a = [0]*16
    for i,j in combinations(range(16),2):
        x,p = divmod(i,2)
        y,q = divmod(j,2)
        if x==y:
            continue
        d = (y-x)%4
        if len(v)==8:
            if x//4!=y//4:
                w = v[4+d]
            else:
                w = v[2*(x//4)+(d==2)]
            coeff = times(times(1<<p,1<<q),w) >> 1
        elif x//4!=y//4:
            coeff = v[14+4*d+2*p+q]
        elif d==2:
            coeff = v[7*(x//4)+4+p+q]
        else:
            coeff = v[7*(x//4)+(2*p+q if d==1 else 2*q+p)]
        if coeff:
            a[i] |= 1<<j
            a[j] |= 1<<i
    return a


def pi(x):
    return ((x & 0x3f3f)<<2) | ((x & 0xc0c0)>>6)


def rotate4(x):
    return x ^ pi(x) ^ pi(pi(x)) ^ pi(pi(pi(x)))


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            p = x.bit_length()
            if p not in basis:
                basis[p] = x
                break
            x ^= basis[p]
    return len(basis)


def graph_phases(rows):
    q = bytearray(65536)
    for x in range(1,len(q)):
        y = x & (x-1)
        i = (x^y).bit_length()-1
        q[x] = q[y] ^ ((rows[i]&y).bit_count() & 1)
    assert all(q[pi(x)]==q[x] for x in range(65536))
    return q


def twist(rows, q, power):
    # Find signed onsite Pauli conjugates of D and a graph-basis shift v.
    for ga,gb in product((1,2,3), repeat=2):
        g = ga | (gb<<8)
        ag = sum(((r&g).bit_count()%2)<<j for j,r in enumerate(rows))
        h = rotate4(ag) & 0x0303
        t = ((g&h&3).bit_count()%2) + ((g&h&0x300).bit_count()%2)
        if t%2!=power%2:
            continue
        rhs = ag^h
        assert rotate4(rhs)==0
        v = next(x for x in range(65536) if x^pi(x)==rhs)
        def amp(x):
            return 2*(q[x] ^ ((v&x).bit_count()%2))
        # Pick an optional minus sign in the first local Hermitian Pauli.
        adjust = (power-(t+amp(0)-amp(g)))%4
        assert adjust in (0,2)
        for x in range(65536):
            y = pi(x)
            e = t+adjust+2*(h&y).bit_count()+amp(x)-amp(y^g)
            assert e%4==power
        return ga,gb,h&3,(h>>8)&3,v,adjust
    raise AssertionError('no twist')


def site_rep(C):
    S = {LABELS.index(int(i)) for i in C}
    out = []
    for _ in range(4):
        V = {LABELS[i] for i in S}
        out.append(''.join(map(str,sorted(V if 0 in V else set(range(8))-V))))
        S = {i-i%4+(i+1)%4 for i in S}
    return min(out)


def verify():
    cases = {(c,):bits for c,bits in SINGLES.items()} | PAIRS
    for bad,bits in cases.items():
        rows = matrix(bits)
        q = graph_phases(rows)
        wi = twist(rows,q,3)
        wr = twist(rows,q,0)
        failure = {}
        for C in combinations(range(8),4):
            if 0 not in C:
                continue
            I = sum(3<<(2*LABELS.index(i)) for i in C)
            rk = rank([r & ~I for i,r in enumerate(rows) if I & (1<<i)])
            if rk!=8:
                failure[''.join(map(str,C))] = rk
        assert {site_rep(C) for C in failure} == set(bad)
        print("bad orbits",','.join(bad),"bad cut:binary-rank",failure,
              "i^3 and i^0 twists (gA,gB,hA,hB,v,sign exponent)",wi,wr)
    tested = sorted(frozenset(s) for s in cases)
    cores = []
    for n in range(13):
        for subset in combinations(TESTS,n):
            I = frozenset(subset)
            if all(I & b for b in tested) and not any(J<=I for J in cores):
                cores.append(I)
    print("Inclusion-minimal hitting sets of displayed failures:")
    for I in cores:
        print(len(I),','.join(sorted(I)))
    assert len(cores)==2 and all(len(c)==10 for c in cores)
    print("PASS: normalized graph tensors have a full twist witness for both characters.")


if __name__ == '__main__':
    verify()

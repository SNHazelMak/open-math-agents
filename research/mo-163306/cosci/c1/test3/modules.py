"""Check the no-four-orbit module argument over tiny binary modules."""
from itertools import product

def check(n):
    N = 1 << n
    X = tuple(range(N))
    def mat(cols):
        a = [0]
        for c in cols:
            a += [v ^ c for v in a]
        return tuple(a)
    def mul(a,b):
        return tuple(a[x] for x in b)
    def img(a):
        return frozenset(x^a[x] for x in X)
    def dual(a):
        return mat([sum(((a[1<<i]>>j)&1)<<i for i in range(n)) for j in range(n)])
    # Simultaneous upper unitriangular action; these are arbitrary 2-group
    # actions up to a common choice of a flag.
    mats = [mat(c) for c in product(*(range(1<<i,2<<i) for i in range(n)))]
    invol = [a for a in mats if mul(a,a)==X]
    count = [0,0,0,0]
    for t in mats:
        t2 = mul(t,t)
        if t2==X or mul(t2,t2)!=X:
            continue
        U,B = img(t),img(t2)
        dt = dual(t)
        for s in invol:
            if mul(t,s)!=mul(s,t):
                continue
            count[0] += 1
            C = img(s)
            if not B<=C or not B<=img(mul(t2,s)): continue
            count[1] += 1
            ds = dual(s)
            def orbit(v):
                T = {v,dt[v],dt[dt[v]],dt[dt[dt[v]]]}
                return len(T|{ds[x] for x in T})
            sizes = {orbit(v) for v in X}
            if 4 in sizes or 8 not in sizes: continue
            count[2] += 1
            if len(U& C)*2 < len(U): continue
            count[3] += 1
            assert len(C)<=4
            if C!=B:
                assert len(U)==len(C)==2*len(B)
                assert all(t[x]==x for x in B)
    print(n,count)

for dim in [3,4,5]:
    check(dim)

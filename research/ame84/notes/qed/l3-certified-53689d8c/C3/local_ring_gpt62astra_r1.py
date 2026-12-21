"""Local binary-linear endomorphisms of the I0 passing cyclic graph labels."""
from collections import Counter

from check_ten_gpt62astra_r1 import A, B, WIDTH, ONES, PLANES, TESTS, graph, full_rank


def null(B, n):
    p = {}
    for r in B:
        while r:
            i = r.bit_length()-1
            if i not in p:
                p[i]=r
                break
            r ^= p[i]
    out = []
    for j in range(n):
        if j in p: continue
        x = 1<<j
        for i in sorted(p):
            x |= ((p[i]&x).bit_count()%2)<<i
        out.append(x)
    return out


def ring(a):
    # Basis input x=e_v, z=Gamma e_v. Apply local M, impose z'=Gamma x'.
    constraints = []
    for v in range(16):
        coeff = []
        for site in range(8):
            e = sum(int(k==v)<<p | (a[k][v]<<(2+p)) for p,k in enumerate((2*site,2*site+1)))
            coeff.append(e)
        for i in range(16):
            r = coeff[i//2]<<(16*(i//2)+4*(2+i%2))
            for j in range(16):
                if a[i][j]:
                    r ^= coeff[j//2]<<(16*(j//2)+4*(j%2))
            constraints.append(r)
    return null(constraints,128)


def mm(u,v):
    out = 0
    for i in range(4):
        for j in range(4):
            if u>>(4*i+j)&1:
                out ^= ((v>>(4*j))&15)<<(4*i)
    return out


ID = 0x8421
J = 0x2184


def symp(u):
    transpose = sum((u>>(4*i+j)&1)<<(4*j+i) for i in range(4) for j in range(4))
    return mm(mm(transpose,J),u)==J


def symmetry_types(edges, h):
    a = graph(edges,[(h>>j)&1 for j in range(14)],1)
    ranks = []
    for t in TESTS[11:]:
        r = [i for i in range(16) if str(i//2) in t]
        c = sorted(set(range(16))-set(r))
        cross = [sum(a[i][j]<<k for k,j in enumerate(c)) for i in r]
        ranks.append(8-len(null(cross,8)))
    basis = ring(a)
    space = [0]
    for b in basis: space += [x^b for x in space]
    hols = Counter()
    for m in space:
        u = [m>>(16*i)&65535 for i in range(8)]
        if not all(map(symp,u)): continue
        order = []
        for cycle in (A,B):
            s = ID
            for i in (*cycle[1:],cycle[0]): s=mm(u[i],s)
            it=s
            n=1
            while it!=ID:
                it=mm(it,s)
                n+=1
                assert n<=12
            order.append(n)
        hols[tuple(order)] +=1
    return tuple(sorted(ranks)),len(basis),tuple(sorted(hols.items()))


def all_passing():
    for v in range(4096):
        c=[v>>j&15 for j in (0,4,8)]
        edges=c+[9^c[0]^c[1]^c[2]]
        a = graph(edges,PLANES,ONES)
        m=ONES
        for t in TESTS[:11]:
            m &= full_rank(a,t,ONES)
            if not m: break
        while m:
            i=m&-m
            yield edges,i.bit_length()-1
            m ^=i


if __name__=="__main__":
    counts = Counter()
    for edges,h in all_passing():
        key=symmetry_types(edges,h)
        if key not in counts: print("example",edges,h,"type",key,flush=True)
        counts[key]+=1
    print("normalized graph counts by ring dimension and holonomy order types:")
    for k,n in counts.items(): print(k,n)

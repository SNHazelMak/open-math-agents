"""Look for R2' countercontrols among three-dimensional Jordan blocks."""
from itertools import product, combinations_with_replacement
from collections import Counter


def rep(pair):
    return min(pair, tuple((-x) % 4 for x in pair))


def cod(xs):
    return tuple(sorted(rep(x) for x in xs))


def ker(xs):
    return min(cod([((a + i*b) % 4, (2*j*a + b) % 4) for a,b in xs])
               for i,j in product(range(2),repeat=2))


def edge(xs):
    return min(cod([((a*i+b*j) % 4,(a*k+b*l) % 4) for a,b in xs])
               for i,j,k,l in product(range(4),repeat=4) if (i*l-j*k)%2)


def dr(xs):
    return sum(2 if a%2 else int(bool(a or b)) for a,b in xs)


pool = sorted({(*rep((a,b)),c) for a,b,c in product(range(4),range(4),[0,2]) if a or b or c})
for n in range(3,10):
    ans = 0
    for t in combinations_with_replacement(pool,n):
        p = Counter((a%2,b%2) for a,b,c in t)
        if not p[1,0]==p[0,1]==p[1,1] or not p[1,0]:
            continue
        m = [(a,c) for a,b,c in t]
        vs = [[((i*a+b+j*c)%4,(2*a)%4) for a,b,c in t]
              for i,j in [(0,0),(1,0),(0,1),(1,1)]]
        if dr(m)!=dr(vs[0]) or dr(m)!=dr(vs[1]) or dr(m) in [dr(vs[2]),dr(vs[3])]:
            continue
        if not ker(m)==ker(vs[0])==ker(vs[1]):
            continue
        if edge([(a,b) for a,b,c in t])==edge([((a+c)%4,b) for a,b,c in t]):
            print("R2",t,ker(m),[dr(x) for x in vs],flush=True)
            ans+=1
            if ans>=4: break
    print(n,ans,flush=True)
    if ans: break

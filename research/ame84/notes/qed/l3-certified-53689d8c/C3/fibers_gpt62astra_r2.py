"""Signed pair moments of the four-word high-bit fibers."""
from itertools import combinations, product
from collections import Counter
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from period2_gpt62astra_r2 import census

def turn(i):
    return (i//4)*4+(i+1)%4

def pi(h):
    return sum(((h>>i)&1)<<turn(i) for i in range(8))

def lift(t):
    a,b,c,d=t
    return (a,b,a,b,c,d,c,d)

def solve(base):
    p=IDPool()
    cs=[]
    hs=list(h for h in range(256) if h.bit_count()%2==0)
    def label(h,i,j,s):
        opts=[]
        for _ in range(4):
            i,j=sorted((i,j))
            opts.extend([(h,i,j,s),(h^255^(1<<i)^(1<<j),i,j,-s)])
            h,i,j=pi(h),turn(i),turn(j)
        return p.id(min(opts))
    for h in hs:
        if h!=min(h,pi(h),pi(pi(h)),pi(pi(pi(h)))):continue
        for i,j in combinations(range(8),2):
            cs.append([-label(h,i,j,1),-label(h,i,j,-1)])
        for i,j,k in combinations(range(8),3):
            for a,b,c in [(i,j,k),(i,k,j),(j,i,k)]:
                for u,v in product((1,-1), repeat=2):
                    cs.append([-label(h,a,b,u),-label(h,b,c,v),label(h,a,c,u*v)])
        for cols in combinations(range(8),4):
            cs.append([label(h,i,j,s) for i,j in combinations(cols,2) for s in (1,-1)])
    for h in hs:
        ws=[lift(w) for w in base if sum((a>>1)<<i for i,a in enumerate(lift(w)))==h]
        if not ws:continue
        assert len(ws)==4
        for i,j in combinations(range(8),2):
            z=sum((-1)**((w[i]^w[j])%2) for w in ws)
            for s in (-1,1):
                cs.append([(1 if z==4*s else -1)*label(h,i,j,s)])
    def test(name):
        with Solver(name='g4',bootstrap_with=cs) as so:
            so.conf_budget(3000)
            ret=so.solve_limited()
            print(name,len(cs),p.top,ret,flush=True)
            if ret:
                sol={l for l in so.get_model() if l>0}
                assert all(any((abs(l) in sol)==(l>0) for l in cl) for cl in cs)
            return ret
    if test('pair consistency') is False:return
    # For exterior high index k, no first Fourier coefficient can survive:
    # the complement partner flips k and the value. Equivalently, on the
    # k=0 side, conditional on the two interior highs, sum of z equals 0.
    for i,j in combinations(range(8),2):
        for k in set(range(8))-{i,j}:
            if (i,j,k)!=min((sorted((f[0],f[1]))[0], sorted((f[0],f[1]))[1], f[2]) for f in
                              [tuple((a//4)*4+(a+t)%4 for a in (i,j,k)) for t in range(4)]):
                continue
            for a,b in product(range(2),repeat=2):
                group=[h for h in hs if h>>i&1==a and h>>j&1==b and h>>k&1==0]
                vs=[v for h in group for v in [label(h,i,j,1),-label(h,i,j,-1)]]
                cs.extend(CardEnc.equals(vs,bound=len(group),vpool=p,encoding=EncType.seqcounter).clauses)
    test('including exterior singletons')

if __name__=='__main__':
    for ws,n in census():
        if len(ws)==32:solve(ws)

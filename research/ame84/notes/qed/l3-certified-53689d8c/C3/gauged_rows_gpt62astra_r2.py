"""Witness packing after continuous C1 gauging AND all C2 comparisons."""
import sys
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"twisted-44-nogo-96644ba6"/"L3"))
import transport_verify_r1 as tv


def symp(a,b):
    return (((a&3)&(b>>2))^((b&3)&(a>>2))).bit_count()%2


def label(p,t):
    return 0 if p==0 else 1 if p==t else 2+symp(p,t)


def rotate(w):
    return w[3:4]+w[:3]+w[7:8]+w[4:7]


@cache
def key(w):
    s = []
    for _ in range(4):
        s.extend([w,tuple((1-c if c<2 else c) for c in w)])
        w = rotate(w)
    return min(s)


def twists(mat):
    q=tv.graph_phases(mat)
    for a,b in product((1,2,3),repeat=2):
        g=a+(b<<8)
        ag=sum((((r&g).bit_count()%2)<<j) for j,r in enumerate(mat))
        h=tv.rotate4(ag)&0x303
        t=((g&h&3).bit_count()%2)+((g&h&0x300).bit_count()%2)
        if t%2!=1:
            continue
        v=next(x for x in range(65536) if x^tv.pi(x)==ag^h)
        amp=lambda x: 2*(q[x]^((v&x).bit_count()%2))
        adj=(3-(t+amp(0)-amp(g)))%4
        assert adj in (0,2)
        for x in range(65536):
            y=tv.pi(x)
            assert (t+adj+2*(h&y).bit_count()+amp(x)-amp(y^g))%4==3
        yield (a+4*(h&3),b+4*(h>>8))


def make(code):
    mat=tv.matrix(code)
    paulis=[]
    for x in range(1,65536):
        z=sum(((r&x).bit_count()%2)<<j for j,r in enumerate(mat))
        local=tuple(((x>>(2*j))&3)+4*((z>>(2*j))&3) for j in range(8))
        if sum(p!=0 for p in local)<=4:
            paulis.append(local)
    cuts=[{tv.LABELS.index(int(i)) for i in name} for name in tv.TESTS]
    for a,b in twists(mat):
        base=[tuple(label(p,(a,b)[i//4]) for i,p in enumerate(w)) for w in paulis]
        for swap in range(2):
            cover=[set(),set()]
            for w in base:
                w=w[4:]+w[:4] if swap else w
                for reflect in range(2):
                    pair=[w[:4],w[4:]]
                    if reflect:
                        pair=[p[::-1] for p in pair]
                    for k in range(4):
                        m=pair[0][k:]+pair[0][:k]+pair[1]
                        side={i for i,p in enumerate(m) if p}
                        # Both alternating cuts and the cycle cut must be flat
                        # throughout this continuous/discrete orbit.
                        for name in ("0127","0235","0246"):
                            s={tv.LABELS.index(int(i)) for i in name}
                            assert not (side<=s or side.isdisjoint(s))
                        for c,name in zip(cuts,tv.TESTS):
                            if side<=c:
                                cover[0].add(key(m))
                                if name not in ("0136","0145"):
                                    cover[1].add(key(m))
            yield (code,a,b,swap),cover


def retained():
    W=np.load(HERE.parent/"C1"/"retained_labels_claudeopus55_r1.npy",allow_pickle=False)
    assert W.shape==(299140,) and len(np.unique(W))==299140
    pattern=np.zeros(W.shape,dtype=np.uint32)
    for j in range(8):
        x=(W>>(2*j))&3
        z=(W>>(16+2*j))&3
        t=np.where((x|z)==0,0,np.where((x==0)&(z==2),1,np.where((x&2)==0,2,3)))
        pattern=(pattern<<2)|t.astype(np.uint32)
    u,n=np.unique(pattern,return_counts=True)
    c=Counter()
    for v,m in zip(u,n):
        c[key(tuple((int(v)>>(14-2*j))&3 for j in range(8)))]+=int(m)
    return c


def bound(rows,counts=None):
    unique={}
    for rec,fail in rows:
        unique.setdefault(frozenset(fail),rec)
    fails=list(unique)
    types=sorted(set.union(*(set(s) for s in fails)))
    patterns=sorted({tuple(int(t in s) for s in fails) for t in types})
    res=linprog(-np.ones(len(fails)),A_ub=np.array(patterns),b_ub=np.ones(len(patterns)),bounds=(0,None),method="highs")
    assert res.success
    y=[Fraction(float(x)).limit_denominator(10000) for x in res.x]
    assert all(v>=0 for v in y) and all(sum(v for v,b in zip(y,p) if b)<=1 for p in patterns)
    print("different failure supersets",len(fails),"row types",len(types),"packing",sum(y))
    for s,v in zip(fails,y):
        if v:
            print("  ",unique[s],"superset size",len(s),"weight",v)
    if counts:
        num,s=min(((sum(counts[k] for k in s),s) for s in fails),key=lambda p:p[0])
        print("smallest full-W omitted superset",num,"retained simultaneous zeros",299140-num,
              "for graph/twists/swap",unique[s])
        print("omitted canonical row types:",["".join(map(str,k)) for k in sorted(s)])


if __name__=="__main__":
    families=[]
    for names,code in ({(c,):bits for c,bits in tv.SINGLES.items()} | tv.PAIRS).items():
        if set(names)&{"0127","0235"}:
            continue
        families.extend(make(code))
    for i,name in enumerate(("full","I0")):
        print(name,"full-C2 shell")
        bound([(r,s[i]) for r,s in families],retained() if i==0 else None)

"""Exhaustive support propagation, no SAT search or physical phases."""
from itertools import product,combinations
from collections import defaultdict,Counter
from period2_gpt62astra_r2 import census

P=((0,2),(1,3),(4,6),(5,7))

def fixed(w):
    a,b,c,d=w
    return a,b,a,b,c,d,c,d

def high(w):return tuple(x>>1 for x in w)

def allowed(D):
    lifted={fixed(w) for w in D}
    out=set()
    for w in product(range(4),repeat=8):
        if w in lifted:
            out.add(w);continue
        h=high(w)
        if sum(h)%2:continue
        eq=sum(w[i]==w[j] for i,j in P)
        neq=sum(h[i]!=h[j] for i,j in P)
        if eq!=(1 if neq==2 else 0):continue
        if neq==0 and sum(h[i] for i,j in P)%2:continue
        if any(sum(a!=b for a,b in zip(w,x))<3 for x in lifted):continue
        ok=True
        for side in product((0,1),repeat=4):
            r=tuple(w[p[t]] for p,t in zip(P,side))
            c=tuple(w[p[1-t]] for p,t in zip(P,side))
            if (r in D)!=(c in D):
                ok=False;break
        if ok:out.add(w)
    return out,lifted

def sub(w,C):
    a,b,c,d=C
    return w[a]*64+w[b]*16+w[c]*4+w[d]

def prop(D):
    W,req=allowed(D)
    print("Physical allowed words",len(W),"required",len(req),flush=True)
    order=sorted(W); W=set(range(len(order)))
    req={i for i,w in enumerate(order) if w in req}
    cuts=list(combinations(range(8),4))[:35]
    assert all(0 in c for c in cuts)
    tables=[]
    for c in cuts:
        j=sorted(set(range(8))-set(c))
        tables.append([(sub(w,c),sub(w,j)) for w in order])
    for it in range(32):
        pre=len(W),len(req)
        for c,lookup in zip(cuts,tables):
            rows=[{} for _ in range(256)]
            cols=[{} for _ in range(256)]
            for idx in W:
                r,t=lookup[idx];rows[r][t]=idx;cols[t][r]=idx
            groups=rows+cols
            for g in groups:
                if len(g)<2:
                    print("Contradiction (<2):",it,c);return False
                if len(g)==2:req.update(g.values())
            rm=set()
            for g in groups:
                f=req.intersection(g.values())
                if len(f)>2:
                    print("Contradiction (>2):",it,c);return False
                if len(f)==2:
                    rm.update(set(g.values())-f)
            for r,row in enumerate(rows):
                for t,idx in row.items():
                    if not any(len(row.keys() & rows[q].keys())>1 for q in cols[t] if q!=r):
                        rm.add(idx)
            if rm&req:
                print("Contradiction (removed required):",it,c);return False
            W-=rm
        print("Pass",it+1,"available",len(W),"required",len(req),flush=True)
        if (len(W),len(req))==pre:break
    print("Single-word closure inconclusive; high-fiber candidate counts",Counter(
        Counter(high(order[i]) for i in W).values()))
    return [order[i] for i in sorted(W)],[order[i] for i in sorted(req)]

if __name__=="__main__":
    for ws,n in census():
        if len(ws)==32: prop(set(ws))

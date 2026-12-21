"""Four-word fiber domains with forced words and pair-complement propagation."""
from itertools import combinations
from collections import Counter,defaultdict
from rectangle_core_gpt62astra_r2 import prop, high
from period2_gpt62astra_r2 import census

def bits(w,k):
    return sum(((a>>k)&1)<<i for i,a in enumerate(w))

def rot(x):
    return ((x<<1)&238)|((x>>3)&17)

def models(W,req):
    groups=defaultdict(set)
    for w in W:groups[bits(w,1)].add(bits(w,0))
    F=defaultdict(set)
    for w in req:F[bits(w,1)].add(bits(w,0))
    pairs=list(combinations(range(8),2))
    res={}
    for h,v in groups.items():
        cand={}
        for a,b,c in combinations(sorted(v),3):
            d=a^b^c
            if d<=c or d not in v or ((a^b)|(a^c))!=255:continue
            if min(x.bit_count() for x in (a^b,a^c,a^d))<3:continue
            ws=(a,b,c,d)
            if not F[h].issubset(ws):continue
            # Enforce pi stabilizer of the high pattern.
            hi=h;zs=ws
            for t in (1,2,3,4):
                hi=rot(hi);zs=tuple(sorted(map(rot,zs)))
                if hi==h:break
            if zs!=ws:continue
            # AME: forbid within-fiber triplets sharing four full digits.
            # This already follows from the coordinate balance of a plane.
            p=m=0
            for j,(i,k) in enumerate(pairs):
                v1=sum(((x>>i)^(x>>k))&1 for x in ws)
                if v1==0:p|=1<<j
                if v1==4:m|=1<<j
            cand[ws]=(p,m)
        res[h]=cand
    print("Initial fiber domain sizes",sorted(Counter(map(len,res.values())).items()),flush=True)
    for it in range(25):
        used={h:[{(p>>j&1)-(m>>j&1) for p,m in c.values()} for j in range(len(pairs))] for h,c in res.items()}
        changes=0
        for h,c in res.items():
            yes=no=yp=ym=0
            for j,(i,k) in enumerate(pairs):
                ss=used[h^255^(1<<i)^(1<<k)][j]
                if 0 not in ss:yes|=1<<j
                if 1 not in ss:ym|=1<<j
                if -1 not in ss:yp|=1<<j
            rm=[key for key,(p,m) in c.items() if p&yp or m&ym or yes&~(p|m)]
            for key in rm:del c[key]
            changes+=len(rm)
        lens=Counter(map(len,res.values()))
        print("Pair propagation",it+1,"deleted",changes,"domains",sorted(lens.items()),flush=True)
        if 0 in lens:return False
        if not changes:break
    return res

if __name__=="__main__":
    for ws,m in census():
        if len(ws)==32:
            w,req=prop(set(ws))
            models(w,req)

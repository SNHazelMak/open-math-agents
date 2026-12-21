"""Use both coarse tensors to screen remaining physical support indicators."""
from itertools import combinations
from collections import defaultdict, Counter
from opposite_gpt62astra_r2 import main
from rectangle_core_gpt62astra_r2 import allowed,sub,high
from incidence_gpt62astra_r2 import seed,rref

def opposite(w):
    a,b,c,d=w
    return a,b,a^1,b^1,c,d,c^1,d^1

def prune(W,F):
    W=set(W);F=set(F)
    cuts=list(combinations(range(8),4))[:35]
    original=set(W)
    for it in range(10):
        sizes=len(W),len(F)
        used=Counter(high(w) for w in F)
        assert max(used.values())<=4
        W={w for w in W if w in F or used[high(w)]<4}
        W={w for w in W if w in F or not any(sum(a!=b for a,b in zip(w,v))<3 for v in F)}
        for C in cuts:
            J=sorted(set(range(8))-set(C))
            row=defaultdict(set);col=defaultdict(set);wt={}
            for w in W:
                r,c=sub(w,C),sub(w,J)
                row[r].add(c);col[c].add(r);wt[r,c]=w
            rq=defaultdict(set);cq=defaultdict(set)
            for w in F:
                r,c=sub(w,C),sub(w,J)
                rq[r].add(c);cq[c].add(r)
            rm=set()
            for (r,c),w in wt.items():
                if len(rq[r])>2 or len(cq[c])>2:return False
                if w not in F and (len(rq[r])==2 or len(cq[c])==2):
                    rm.add(w);continue
                # All four corners must be admissible, even if not yet required.
                candrows=(cq[c]-{r}) or (col[c]-{r})
                candcols=(rq[r]-{c}) or (row[r]-{c})
                # A non-required w may coexist with a previously required
                # word in its row/col only in that very same rectangle.
                if not any(row[v]&candcols for v in candrows):
                    rm.add(w)
            if F&rm:return False
            W-=rm
            for proj in (row,col):
                if len(proj)!=256 or any(len(g)<2 for g in proj.values()):return False
            for r,cs in row.items():
                if len(cs)==2:F.update(wt[r,c] for c in cs)
            for c,rs in col.items():
                if len(rs)==2:F.update(wt[r,c] for r in rs)
            if not F<=W:return False
        if (len(W),len(F))==sizes:break
    return W,F

def joint():
    base,op=main()
    source,req=allowed(set(base))
    for i,words in enumerate(op):
        W=prune(source,req|{opposite(w) for w in words})
        print("Case",i,"pruned",False if W is False else tuple(map(len,W)),flush=True)
        if W:
            n,eq=seed(*W)
            print("Orbit variables",n,len(eq))
            rref(n,eq,3)

if __name__=="__main__":joint()

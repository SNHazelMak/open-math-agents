import sys
sys.argv_saved = ['x', '1', '1']; sys.argv=['x']
import run_b8 as RB
G = RB.G; T = RB.T

def marked_i(A):
    Tm = T.rowsum(T.trans(A))
    for i, row in enumerate(Tm[1:], 1):
        if T.rank(row) != 2: continue
        k = T.span(row).index(0, 1)
        j = next(v for v in range(1, 8) if v != i)
        b = next(v for v in range(1, 8) if v not in T.span([i, j]))
        x = next(v for v in range(1, 8) if v != k)
        y = next(v for v in range(1, 8) if v not in T.span([k, x]))
        yield i, T.normal(tuple(tuple(T.span(Tm[r])[p] for p in (k, x, y)) for r in (i, j, b)))

As=set()
for a in G.enum(1,1):
    A=G.matrix(a)
    if G.cd_ok(A): As.add(T.normal(A))
from collections import Counter
stat=Counter(); surv=[]
for A in sorted(As):
    R=T.rowsum(A)
    r1=[m for m in range(1,8) if T.rank(R[m])==1]
    for i,B in marked_i(A):
        inY = any(T.span(R[m])[i]==0 for m in r1)
        for tn in set(T.embeddings(A[:2],B)):
            if T.regular(B,tn):
                stat[(len(r1), inY)]+=1
                if not inY: surv.append((A,i,B,tn))
print(stat)
print(len(surv))
for s in surv[:5]: print(s)

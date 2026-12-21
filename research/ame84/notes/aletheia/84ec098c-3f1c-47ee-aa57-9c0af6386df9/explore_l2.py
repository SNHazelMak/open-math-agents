import sys, gzip, json
from pathlib import Path
from itertools import product
import numpy as np
B6 = Path(__file__).resolve().parent.parent / 'b6f17083-ae42-422e-b3c8-af4a8d101049'
sys.path.insert(0, str(B6))
import verify as V

cs, ids, bs, F, S = V.pauli_cells()
hs = V.histogram_keys(); hix = {h:i for i,h in enumerate(hs)}
# reconstruct per-histogram a (as in verify.main)
badA=set()
for w,a,s in V.sign_checks():
    if a:
        u=[ids[w[i],w[j]] for i,j in V.PAIRS]
        badA.add(hix[tuple(u.count(z) for z in range(16))])
def rep(h):
    digits=[min(C) for i,C in enumerate(cs) for _ in range(h[i])]
    th=[ids[u^4,v^4] for u,v in digits]
    th=tuple(th.count(i) for i in range(16))
    vals=sum((list(d) for d in digits),[])
    m=max(vals.count(0),vals.count(4))
    if (hix[h] in badA or hix[th] in badA or sum(a&1 for a in vals)%2 or 4<=m<8):
        return None
    return min(hix[h],hix[th])
groups=[rep(h) for h in hs]
keys=sorted(set(groups)-{None})
w=json.loads(gzip.decompress((B6/'primal.json.gz').read_bytes()))
d=int(w['d']); x=list(map(int,w['n']))
assign=dict(zip(keys,x)); assign[None]=0
ahist=[assign[g] for g in groups]
def a_of(cells4):
    return ahist[hix[tuple(cells4.count(t) for t in range(16))]]
def form(a,b): return V.bracket(a,b)
# L2 class: per pair (x,x); Gvec class: (x^4, x)
aL=np.zeros(16**4); aG=np.zeros(16**4)
for idx,xs in enumerate(product(range(16),repeat=4)):
    aL[idx]=a_of([ids[x_,x_] for x_ in xs])/d
    aG[idx]=a_of([ids[x_^4,x_] for x_ in xs])/d
H=np.array([[(-1)**form(x_,n) for x_ in range(16)] for n in range(16)],float)
def wht(v):
    t=v.reshape(16,16,16,16)
    for ax in range(4):
        t=np.moveaxis(np.tensordot(H,t,axes=([1],[ax])),0,ax)
    return t.reshape(-1)/16**4
A=wht(aL); AG=wht(aG)
print('aL sum',aL.sum(),'aG sum',aG.sum(), 'aL[0]',aL[0])
print('min A',A.min(),'max A',A.max())
print('min A-|AG|',(A-np.abs(AG)).min())
i=np.argmin(A-np.abs(AG)); print('worst nu',np.unravel_index(i,(16,)*4),A[i],AG[i])

"""Load the b6f17083 rational witness and expose its class-0 tables (float and exact integer numerators)."""
import sys, gzip, json
from pathlib import Path
from itertools import product
import numpy as np
B6 = Path(__file__).resolve().parent.parent / 'b6f17083-ae42-422e-b3c8-af4a8d101049'
sys.path.insert(0, str(B6))
import verify as V

def load():
    cs, ids, bs, F, S = V.pauli_cells()
    hs = V.histogram_keys(); hix = {h:i for i,h in enumerate(hs)}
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
    index=[hix[tuple(u.count(t) for t in range(16))] for u in product(range(16),repeat=4)]
    vals=[ahist[i] for i in index]            # ordered pair-type grid -> numerator of a
    return dict(cs=cs,ids=ids,bs=bs,F=F,S=S,hix=hix,ahist=ahist,vals=vals,d=d)

def grid_transform_float(vals,K):
    t=np.array(vals,dtype=float).reshape(16,16,16,16)
    K=np.array(K,dtype=float)
    for ax in range(4):
        t=np.moveaxis(np.tensordot(K,t,axes=([1],[ax])),0,ax)
    return t.reshape(-1)

def class0_tables(W, exact=False):
    """a_L,a_G,b_L,b_G on the ordered 16^4 grid of pair labels x (pairs in PAIRS order).
    a at (x,x) per pair / at (x^4,x); b likewise; values are numerators over d (a) or 65536*d (b)."""
    ids,bs,vals=W['ids'],W['bs'],W['vals']
    if exact:
        st=V.transform(list(vals),W['S'])
    else:
        st=grid_transform_float(vals,W['S'])
    aL=[];aG=[];bL=[];bG=[]
    for xs in product(range(16),repeat=4):
        cL=[ids[x,x] for x in xs]; cG=[ids[x^4,x] for x in xs]
        aL.append(vals[np.ravel_multi_index(cL,(16,)*4)]); aG.append(vals[np.ravel_multi_index(cG,(16,)*4)])
        sL=[bs[x,x] for x in xs]; sG=[bs[x^4,x] for x in xs]
        bL.append(st[np.ravel_multi_index(sL,(16,)*4)]); bG.append(st[np.ravel_multi_index(sG,(16,)*4)])
    return aL,aG,bL,bG

if __name__=='__main__':
    W=load(); d=W['d']
    aL,aG,bL,bG=class0_tables(W)
    aL=np.array(aL,float)/d; aG=np.array(aG,float)/d; bL=np.array(bL)/(65536*d); bG=np.array(bG)/(65536*d)
    np.savez_compressed('witness_class0_float.npz',aL=aL,aG=aG,bL=bL,bG=bG)
    for n,v in (('aL',aL),('aG',aG),('bL',bL),('bG',bG)):
        print(n,'zeros',int(np.sum(v==0)),'sum',v.sum(),'max nonanchor',np.sort(v)[-3:])

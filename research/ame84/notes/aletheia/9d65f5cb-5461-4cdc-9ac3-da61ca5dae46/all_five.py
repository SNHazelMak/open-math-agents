"""Sparse rational corrections for all five-site operator coefficients.

The dense arrays only index 16^5 single Pauli labels, never a moment matrix.
"""
import sys
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product

from raw_five import HERE, cv, gzip, in_h, json, np, pack, physical_readouts, rc, rot, word


def main():
    data=json.loads(gzip.decompress((cv.HERE/"extended_primal.json.gz").read_bytes()))
    a,den,key,(hs,hi,cells,ids,*_) = cv.decode_primal(data["primal"])
    p=np.asarray(list(map(int,data["p_num"])),np.int64)
    md=4*int(data["p_den"])
    lab,phase=cv.sector()
    means=[physical_readouts(f,p,lab,phase) for f in ("L","G")]
    def mean(w):
        fam=int(w[0]!=w[2])
        return Q(int(means[fam][rc.pack(tuple(w[j] for _,j in cv.PAIRS))]),md)
    grid=[a[hi[tuple(u.count(i) for i in range(16))]] for u in product(range(16),repeat=4)]
    tab=np.array([v if v<den else -1 for v in grid],np.int64)
    ct=np.asarray([[ids[i,j] for j in range(16)] for i in range(16)])
    def nums(x):
        z=0
        for i,j in cv.PAIRS:
            z=16*z+ct[(x>>(4*i))&15,(x>>(4*j))&15]
        return tab[z]
    def pmul(u,v):
        return rc.pauli_phase(word(u),word(v))
    def turned(A,k):
        return tuple(sorted(4*(j//4)+(j+k)%4 for j in A))
    cuts=[A for A in combinations(range(8),5) if A==min(turned(A,k) for k in range(4))]
    assert len(cuts)==14
    labels=np.arange(16**5,dtype=np.uint32)
    digits=[(labels>>(4*i))&15 for i in range(5)]
    full=np.logical_and.reduce([d!=0 for d in digits])
    nofour=np.logical_and.reduce([d!=4 for d in digits])
    scales={}
    unresolved=[]
    for A in cuts:
        W=sum((d<<(4*j)) for d,j in zip(digits,A))
        restrict=lambda x: sum(((x>>(4*j))&15)<<(4*t) for t,j in enumerate(A))
        z=nums(W)
        active=full&(z>0)
        assert z[full].min()>=0
        H=in_h(W)
        # Contributions from known products of nonzero H means, corrected
        # to a signed square below if both labels share an orbit.
        mh={int(u):mean(word(u)) for u in W[active&H]}
        residual=defaultdict(Q)
        for u,m in mh.items():
            residual[u]+=14*m
        for u,v in combinations(mh,2):
            e=pmul(u,v)
            if not e%2:
                residual[u^v]-=2*(-1)**(e//2)*mh[u]*mh[v]
        U=W[active]
        V=U
        eps=np.ones(len(U),np.int8)
        mask=pack(tuple(0 if i in A else 15 for i in range(8)))
        pairs={}
        for k in range(1,5):
            V=rot(V)
            eps*=np.where((V^(V>>16))&1,-1,1).astype(np.int8)
            for g in (0,0x44444444):
                T=V^g
                keep=(U<T)&((T&mask)==0)
                for i in A:
                    keep &= ((T>>(4*i))&15)!=0
                for u,v,sg in zip(U[keep],T[keep],eps[keep]):
                    u,v,sg=int(u),int(v),int(sg)
                    if g:
                        e=pmul(v^g,g)
                        assert not e%2
                        sg*=(-1)**(e//2)
                    assert pairs.setdefault((u,v),sg)==sg
        for (u,v),sg in pairs.items():
            e=pmul(u,v)
            if e%2:
                continue
            assert z[restrict(u)]==z[restrict(v)]
            change=sg*Q(int(z[restrict(u)]),den)-mh.get(u,0)*mh.get(v,0)
            residual[u^v]-=2*(-1)**(e//2)*change
        need={w:r for w,r in residual.items() if r}
        fresh=active&nofour&~H
        I=labels[fresh]
        av=z[I]
        # Symplectic parity of local labels packed in the 20-bit cut word.
        par=np.asarray([i.bit_count()%2 for i in range(1<<20)],np.bool_)
        load=Q(0)
        pars=[]
        for w,rhs in sorted(need.items()):
            b=restrict(w)
            J=I^b
            sym=(((I>>2)&b) ^ ((b>>2)&I)) & 0x33333
            take=fresh[J] & ~par[sym]
            t=J[take]
            values,counts=np.unique(np.minimum(av[take],z[t]),return_counts=True)
            cap=Q(sum(int(v)*int(c) for v,c in zip(values,counts,strict=True)),den)
            if not cap:
                unresolved.append((A,hex(w),"no eligible edge"))
                continue
            h=rhs/cap
            assert cap*h==rhs
            load+=abs(h)
            pars.append((w,h))
        # This is normalized diagonal dominance, not an eigenvalue test.
        # With one neighbor per output and min(a_i,a_j) the normalized row
        # sum is at most load; each orbit has just one fresh leg on this cut.
        if load>1:
            unresolved.append((A,"coarse budget",str(float(load))))
        name="".join(map(str,A))
        print(name,"related pairs",len(pairs),"raw rows needing repair",len(need),
              "certified load ceil/10000",(load*10000).__ceil__(),flush=True)
        scales[name]={str(w):str(h) for w,h in pars}
    print("Unresolved cuts:",unresolved,flush=True)
    assert not unresolved
    path=HERE/"five_scales.json"
    if "--save" in sys.argv:
        path.write_text(json.dumps(scales,indent=2,sort_keys=True)+"\n")
    else:
        assert json.loads(path.read_text())==scales
    print("All 56 cuts pass; nonzero correction scales across 14 representatives:",
          sum(map(len,scales.values())))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()

"""Gamma-invariant parametrisation of the class-0 blocks V (real) and U (Hermitian) and their exact
A-character block decomposition (A = elementary abelian 2-subgroup of order 256)."""
import numpy as np, pickle, time
NK=8192
class Orbitals:
    def __init__(self):
        with open('gamma_structure.pkl','rb') as f: S=pickle.load(f)
        self.reps=S['reps']; self.rep_of=S['rep_of']; self.TS=S['TS']; self.TA=S['TA']; self.data=S['data']
        self.TP=np.load('gamma_TP.npy').astype(np.int64)
        self.TPinv=np.empty_like(self.TP)
        for k in range(NK): self.TPinv[k,self.TP[k]]=np.arange(NK)
        # global orbital ids
        self.oid={}; self.otype=[]; self.orep=[]
        for r in self.reps:
            root,sig,cj,typ=self.data[r]
            for l0 in sorted(typ):
                self.oid[(r,l0)]=len(self.otype); self.otype.append(typ[l0]); self.orep.append((r,l0))
        self.n=len(self.otype)
        self.rootid=np.full((len(self.reps),NK),-1)
        self.repidx={r:i for i,r in enumerate(self.reps)}
        for r in self.reps:
            root=self.data[r][0]
            self.rootid[self.repidx[r]]=np.array([self.oid[(r,l)] for l in root])
    def lookup(self,K,M):
        """orbital id, sign, conj-flag for pairs (K[i],M[i]):  V[K,M]=v[id];  U[K,M]=sign*kap(u[id])"""
        K=np.asarray(K); M=np.asarray(M)
        r=self.rep_of[K]; ri=np.array([self.repidx[x] for x in r]) if K.ndim else self.repidx[int(r)]
        lp=self.TPinv[K,M]
        ids=self.rootid[ri,lp]
        sig=np.empty(len(K),np.int8); cj=np.empty(len(K),bool)
        for rr in np.unique(r):
            m=r==rr; root,sg,c,_=self.data[rr]
            sig[m]=sg[lp[m]]; cj[m]=c[lp[m]]
        sign=(self.TS[K,r].astype(np.int64)*self.TS[K,lp]*sig).astype(np.int8)
        flag=cj^self.TA[K]
        return ids,sign,flag
    def sizes(self):
        """|O| and counts of conj flags n_plus/n_minus per orbital (over all ordered pairs in O)."""
        size=np.zeros(self.n); nflag=np.zeros((self.n,2))
        for r in self.reps:
            pts=np.flatnonzero(self.rep_of==r)
            root,sg,cj,typ=self.data[r]
            ta=self.TA[pts]
            n_ta=np.array([np.sum(~ta),np.sum(ta)])
            for l0 in typ:
                mem=root==l0
                c0=np.sum(mem&~cj); c1=np.sum(mem&cj)
                o=self.oid[(r,l0)]
                size[o]=len(pts)*mem.sum()
                nflag[o,0]=n_ta[0]*c0+n_ta[1]*c1   # flag False
                nflag[o,1]=n_ta[0]*c1+n_ta[1]*c0   # flag True
        return size,nflag
if __name__=='__main__':
    t0=time.time(); O=Orbitals(); print('orbitals',O.n,time.time()-t0)
    # self-check: lookup of representative pairs returns their own id with sign +1, flag False
    ids,s,f=O.lookup(np.array([r for r,_ in O.orep]),np.array([l for _,l in O.orep]))
    assert np.array_equal(ids,np.arange(O.n)) and np.all(s==1) and not f.any()
    # invariance check with a generator: V[g k, g m] = V[k,m]; U[g k,g m] = s s kap(U[k,m])
    import gamma as gm
    gens=gm.load_gens(); rng=np.random.default_rng(0)
    K=rng.integers(0,NK,20000); M=rng.integers(0,NK,20000)
    for (p,sg,a) in gens:
        i1,s1,f1=O.lookup(K,M); i2,s2,f2=O.lookup(p[K],p[M])
        assert np.array_equal(i1,i2)
        # U[gk,gm] = sg[k]sg[m] kap_a(U[k,m]) : s2*kap(f2)(u) == sg sg * kap_a(s1*kap(f1)(u))
        assert np.all(s2==sg[K]*sg[M]*s1) and np.all(f2==(f1^a))
    print('lookup invariance checks passed',time.time()-t0)
    size,nf=O.sizes(); assert np.isclose(size.sum(),NK*NK) and np.allclose(nf.sum(1),size)
    print('orbital sizes ok')

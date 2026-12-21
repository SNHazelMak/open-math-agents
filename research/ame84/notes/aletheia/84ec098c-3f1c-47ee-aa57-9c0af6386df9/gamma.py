"""Signed-permutation group Gamma on the 8192 orbit states; orbitals for the V (unsigned) and U (signed,
possibly antiunitary) actions.  g = (p, s, a):  (gZ)[p[k]] = s[k] * (conj Z[k] if a else Z[k]);  P'[p[k]] = P[k]."""
import numpy as np, time
NK=8192
def load_gens():
    A=np.load('orbit_actions.npz'); gens=[]
    for nm in ['RA','swapAB','reflect','Hl_A','Sl_A','Sh_A','CZ_A','CNOThl_A']:
        phi=A[nm+'_phi']; s=phi**2
        assert np.allclose(s.imag,0) and np.allclose(abs(s.real),1)
        gens.append((A[nm+'_perm'].astype(np.int64),np.round(s.real).astype(np.int8),bool(A[nm+'_anti'])))
    return gens
def compose(g2,g1):
    p1,s1,a1=g1; p2,s2,a2=g2
    return (p2[p1],(s2[p1]*s1).astype(np.int8),a1^a2)
def inverse(g):
    p,s,a=g; pi=np.argsort(p); return (pi,s[pi].copy(),a)
IDENT=(np.arange(NK),np.ones(NK,np.int8),False)

def structure(gens):
    """reps, rep_of[k], transversal t_k (as arrays tp[k] (perm), ts[k] (signs), ta[k]), Schreier generators."""
    rep_of=np.full(NK,-1); tp={}; ts={}; ta={}
    reps=[]; sch={}
    for s0 in range(NK):
        if rep_of[s0]>=0: continue
        r=s0; reps.append(r); rep_of[r]=r
        T={r:IDENT}; queue=[r]
        while queue:
            x=queue.pop()
            for g in gens:
                y=g[0][x]
                if y not in T:
                    T[y]=compose(g,T[x]); rep_of[y]=r; queue.append(y)
        Tinv={y:inverse(t) for y,t in T.items()}
        S=[]
        seen=set()
        for x,t in T.items():
            for g in gens:
                h=compose(Tinv[g[0][x]],compose(g,t))
                key=(h[0].tobytes(),h[1].tobytes(),h[2])
                if key in seen or (np.array_equal(h[0],IDENT[0]) and np.all(h[1]==1) and not h[2]): continue
                seen.add(key); S.append(h)
        sch[r]=S
        for y,t in T.items(): tp[y],ts[y],ta[y]=t
    return reps,rep_of,tp,ts,ta,sch

def stab_orbits_signed(r,S):
    """Orbits of Stab(r) on columns l, with U-relations U[r,l] = sig[l]*kap(u[root[l]]) (kap=conj if cj[l]).
    Returns root, sig, cj, and type per root: 'C','R','I','0'."""
    root=np.full(NK,-1); sig=np.zeros(NK,np.int8); cj=np.zeros(NK,bool)
    for l0 in range(NK):
        if root[l0]>=0: continue
        root[l0]=l0; sig[l0]=1; cj[l0]=False
        front=np.array([l0])
        while len(front):
            new=[]
            for (p,s,a) in S:
                tgt=p[front]
                m=root[tgt]<0
                if not m.any(): continue
                f=front[m]; t=tgt[m]
                # U[r,h(l)] = s(r) s(l) kap_h(U[r,l]) = s(r)s(l) kap_h(sig_l kap_l(u)) 
                root[t]=l0; sig[t]=(s[r]*s[f]*sig[f]).astype(np.int8); cj[t]=cj[f]^a
                new.append(t)
            front=np.unique(np.concatenate(new)) if new else np.array([],int)
    # consistency: for every generator and l: sig[h l] kap_{hl}(u) == s(r)s(l) kap_h(sig_l kap_l(u))
    typ={}
    for l0 in np.unique(root): typ[l0]={'C'}
    for (p,s,a) in S:
        t=p
        lhs_sig=sig[t]; lhs_cj=cj[t]
        rhs_sig=(s[r]*s*sig).astype(np.int8); rhs_cj=cj^a
        same_cj=(lhs_cj==rhs_cj)
        bad_sign=same_cj&(lhs_sig!=rhs_sig)          # u = -u  -> 0
        flip=~same_cj                                 # u = +- conj(u)
        for l in np.flatnonzero(bad_sign): typ[root[l]].add('0')
        for l in np.flatnonzero(flip):
            typ[root[l]].add('R' if lhs_sig[l]==rhs_sig[l] else 'I')
    out={}
    for k,v in typ.items():
        if '0' in v or ('R' in v and 'I' in v): out[k]='0'
        elif 'R' in v: out[k]='R'
        elif 'I' in v: out[k]='I'
        else: out[k]='C'
    return root,sig,cj,out

if __name__=='__main__':
    t0=time.time()
    gens=load_gens()
    reps,rep_of,tp,ts,ta,sch=structure(gens)
    print('reps',len(reps),'schreier gens',[len(sch[r]) for r in reps],time.time()-t0,flush=True)
    nV=0;nU={'C':0,'R':0,'I':0,'0':0}
    data={}
    for r in reps:
        root,sig,cj,typ=stab_orbits_signed(r,sch[r])
        nV+=len(typ)
        for v in typ.values(): nU[v]+=1
        data[r]=(root,sig,cj,typ)
    print('ordered orbitals',nV,'U types',nU,'time',time.time()-t0,flush=True)
    import pickle
    TP=np.stack([tp[k] for k in range(NK)]).astype(np.int16)
    TS=np.stack([ts[k] for k in range(NK)]).astype(np.int8)
    TA=np.array([ta[k] for k in range(NK)])
    with open('gamma_structure.pkl','wb') as f:
        pickle.dump(dict(reps=reps,rep_of=rep_of,TS=TS,TA=TA,data=data),f)
    np.save('gamma_TP.npy',TP)
    print('saved',time.time()-t0)

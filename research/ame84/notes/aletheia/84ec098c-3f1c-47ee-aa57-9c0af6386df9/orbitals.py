"""Orbits and orbitals of the sector symmetry group on the 8192 orbit states (Schreier generators)."""
import numpy as np, time
def orbit_structure(perms,n=8192):
    gens=list(perms)
    inv=[np.argsort(p) for p in gens]
    seen=np.full(n,-1); reps=[]
    trans={}  # point -> permutation mapping rep to point
    out=[]
    for s in range(n):
        if seen[s]>=0: continue
        r=s; reps.append(r); seen[r]=r
        T={r:np.arange(n)}; queue=[r]
        while queue:
            x=queue.pop()
            for g in gens:
                y=g[x]
                if y not in T:
                    T[y]=g[T[x]]; seen[y]=r; queue.append(y)
        # Schreier generators of Stab(r): t_{g x}^{-1} g t_x
        sch=[]
        Tinv={y:np.argsort(t) for y,t in T.items()}
        for x,t in T.items():
            for g in gens:
                h=Tinv[g[x]][g[t]]
                if not np.array_equal(h,np.arange(n)): sch.append(h)
        # orbits of stabiliser on all points
        lab=np.arange(n)
        while True:
            old=lab.copy()
            for h in sch:
                m=np.minimum(lab,lab[h]); np.minimum.at(m,h,m); lab=m
            while True:
                l2=lab[lab]
                if np.array_equal(l2,lab): break
                lab=l2
            if np.array_equal(lab,old): break
        out.append((r,len(T),lab,len(sch)))
    return out
if __name__=='__main__':
    t0=time.time()
    P=np.load('orbit_perms.npz'); perms=[P[k] for k in P.files]
    res=orbit_structure(perms)
    tot=0
    for r,sz,lab,ns in res:
        k=len(np.unique(lab)); tot+=k
        print('rep',r,'orbit size',sz,'stabiliser orbits',k,'schreier gens',ns,flush=True)
    print('total ordered orbitals',tot,'time',time.time()-t0)
    np.savez_compressed('orbitals.npz',reps=np.array([r for r,*_ in res]),sizes=np.array([s for _,s,*_ in res]),
                        stablab=np.array([l for *_,l,_ in res]))

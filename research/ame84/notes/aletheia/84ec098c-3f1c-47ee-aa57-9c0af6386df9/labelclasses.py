"""Label classes (symmetry orbits + equal readout functionals) for the class-0 readout families."""
import numpy as np
import readout as ro

def uf_components(n,edges):
    parent=np.arange(n)
    def find_all(p):
        while True:
            pp=p[p]
            if np.array_equal(pp,p): return p
            p=pp
    for a,b in edges:
        m=a>=0
        a=a[m]; b=b[m]
        while True:
            pa=parent[a]; pb=parent[b]
            lo=np.minimum(pa,pb)
            if np.all(pa==pb): break
            np.minimum.at(parent,pa,lo); np.minimum.at(parent,pb,lo)
            parent=find_all(parent)
    return find_all(parent)

def families():
    return {'L':(ro.readL,None),'G':(ro.readG,None)}

def label_classes(read,perms,phase_fns=None,seed=0):
    rng=np.random.default_rng(seed)
    N=ro.N
    edges=[]
    zero=None
    for nm,perm in perms.items():
        pf=None if phase_fns is None else phase_fns[nm]
        lm,z=ro.label_map(read,perm,pf,rng)
        zero=z if zero is None else zero
        edges.append((np.arange(N)[lm>=0],lm[lm>=0]))
    # duplicates: equal |readout| for two random states
    r1=rng.normal(size=ro.NK); r2=rng.normal(size=ro.NK)
    if phase_fns is not None:
        r1=r1+1j*rng.normal(size=ro.NK); r2=r2+1j*rng.normal(size=ro.NK)
    key=np.round(np.abs(read(r1)),9)+1e3*np.round(np.abs(read(r2)),9)
    order=np.argsort(key,kind='stable'); sk=key[order]
    same=np.flatnonzero(np.abs(np.diff(sk))<1e-7)
    edges.append((order[same],order[same+1]))
    comp=uf_components(N,edges)
    comp[zero]=-1
    return comp

if __name__=='__main__':
    P=np.load('orbit_perms.npz'); perms={k:P[k] for k in P.files}
    w=np.load('witness_class0_float.npz')
    out={}
    for fam,(read,_) in families().items():
        comp=label_classes(read,perms)
        tab=w['a'+fam]
        ids=np.unique(comp[comp>=0])
        spread=max(np.ptp(tab[comp==i]) for i in ids)
        print(fam,'classes',len(ids),'max witness spread within class',spread)
        out[fam]=comp
    np.savez_compressed('label_classes.npz',**out)

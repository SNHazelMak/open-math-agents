"""Symmetrise the first-moment Farkas certificate over the sector symmetry group (signed label orbits).
Output: label list with integer-rational weights d_x such that G[k] = sum_x d_x w_x[k] <= -1 for every orbit state k."""
import numpy as np, pickle
from fractions import Fraction
import readout as ro
A=np.load('orbit_actions.npz')
names=['RA','swapAB','reflect','Hl_A','Sl_A','Sh_A','CZ_A','CNOThl_A']
def wvec(L):
    x=L%65536; e=np.zeros(65536); e[x]=1; v=ro.walsh(e)
    if L>=65536: v=ro.THETA*v
    return v[ro.LAB].sum(axis=1)/4
def label_of_vector(u,fam):
    # find label x in family with w_x = eps*u : use two random probes
    rng=np.random.default_rng(7)
    return None
# precompute readouts for probe states to identify labels
rng=np.random.default_rng(11)
probes=rng.normal(size=(ro.NK,3))
def readall(P,fam): return ro.readL(P) if fam==0 else ro.readG(P)
tables={fam:np.stack([readall(probes[:,i],fam) for i in range(3)],axis=1) for fam in (0,1)}
keys={}
for fam in (0,1):
    T=tables[fam]; a=np.abs(T); 
    # key by rounded absolute values of the three probes
    keys[fam]={}
    for x in range(65536):
        if np.all(a[x]<1e-12): continue
        k=tuple(np.round(a[x],9)); keys[fam].setdefault(k,[]).append(x)
def image(L,perm):
    fam=int(L>=65536); x=L%65536
    u=wvec(L)
    up=np.empty_like(u); up[perm]=u      # (w o p^{-1})[p[k]] = w[k]
    vals=probes.T@up
    k=tuple(np.round(np.abs(vals),9))
    cand=keys[fam].get(k,[])
    for x2 in cand:
        w2=wvec(x2+65536*fam)
        for eps in (1,-1):
            if np.allclose(up,eps*w2,atol=1e-12): return x2+65536*fam,eps
    raise RuntimeError('no image label')
def signed_orbit(L):
    orb={L:1}; queue=[L]
    while queue:
        y=queue.pop()
        for nm in names:
            z,eps=image(y,A[nm+'_perm'])
            s=orb[y]*eps
            if z in orb:
                if orb[z]!=s: return None   # stabiliser flips sign -> orbit average is zero
            else:
                orb[z]=s; queue.append(z)
    return orb
if __name__=='__main__':
    F=np.load('farkas_sym.npz'); c=F['c']; lab=F['labels']; sg=F['sign']
    used=np.flatnonzero(np.abs(c)>1e-9)
    d={}
    for i in used:
        ci=Fraction(round(c[i]*sg[i]))  # integer multipliers
        assert abs(float(ci)-c[i]*sg[i])<1e-8
        orb=signed_orbit(int(lab[i]))
        assert orb is not None
        print('label',lab[i],'c',ci,'orbit size',len(orb),flush=True)
        for z,e in orb.items():
            d[z]=d.get(z,Fraction(0))+ci*e/len(orb)
    G=np.zeros(ro.NK)
    for z,v in d.items(): G+=float(v)*wvec(z)
    print('symmetrised certificate: labels',len(d),' max_k G[k] =',G.max(),' min',G.min())
    pickle.dump({z:(v.numerator,v.denominator) for z,v in d.items()},open('cert_first_moment.pkl','wb'))

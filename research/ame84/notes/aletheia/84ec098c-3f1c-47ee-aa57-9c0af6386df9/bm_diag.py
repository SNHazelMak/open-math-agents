"""Discovery probe: class-0 relaxation with only the *diagonal* coupling (per symmetry orbit sums of
diag V = diag U), V = L L^T, U = M M^*.  Cheap; not a proof of anything."""
import numpy as np, time, sys
from scipy.optimize import minimize
import readout as ro, bm_relax as br
NK=ro.NK
P=np.load('orbit_perms.npz')
def korbits():
    parent=np.arange(NK)
    for _ in range(64):
        old=parent.copy()
        for p in P.files:
            pm=P[p]; m=np.minimum(parent,parent[pm]); np.minimum.at(m,pm,m); parent=m
        parent=parent[parent]
        if np.array_equal(parent,old): break
    _,lab=np.unique(parent,return_inverse=True); return lab
KO=korbits(); NO=KO.max()+1
def obj(x,tabs,r1,r2,mu):
    L=x[:NK*r1].reshape(NK,r1); m=x[NK*r1:].reshape(2,NK,r2); Mc=m[0]+1j*m[1]
    f1,gL,gM=br.readout_terms(L,Mc,tabs,1.0)
    dv=(L*L).sum(1); du=(abs(Mc)**2).sum(1)
    s=np.bincount(KO,weights=dv-du,minlength=NO)
    f2=mu*(s**2).sum(); g=2*mu*s[KO]
    gL=gL+2*g[:,None]*L; gM=gM-2*g[:,None]*Mc
    return f1+f2,np.concatenate([gL.reshape(-1),gM.real.reshape(-1),gM.imag.reshape(-1)])
if __name__=='__main__':
    w=np.load('witness_class0_float.npz'); tabs={k:w[k] for k in ('aL','aG','bL','bG')}
    r1,r2,it,mu=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
    print('symmetry orbits on orbit states',NO,flush=True)
    rng=np.random.default_rng(2)
    x=rng.normal(size=NK*(r1+2*r2))/np.sqrt(NK*max(r1,r2))
    d=rng.normal(size=x.size); h=1e-6
    fp,_=obj(x+h*d,tabs,r1,r2,mu); fm,_=obj(x-h*d,tabs,r1,r2,mu); f0,g0=obj(x,tabs,r1,r2,mu)
    print('grad check',(fp-fm)/(2*h),g0@d,flush=True)
    t0=time.time()
    res=minimize(obj,x,args=(tabs,r1,r2,mu),jac=True,method='L-BFGS-B',options={'maxiter':it,'maxcor':30,'gtol':1e-16,'ftol':1e-24})
    L=res.x[:NK*r1].reshape(NK,r1); m=res.x[NK*r1:].reshape(2,NK,r2); Mc=m[0]+1j*m[1]
    f1,_,_=br.readout_terms(L,Mc,tabs,1.0)
    s=np.bincount(KO,weights=(L*L).sum(1)-(abs(Mc)**2).sum(1),minlength=NO)
    print('readout residual',f1,'diag-coupling residual',(s**2).sum(),'iters',res.nit,'time',time.time()-t0,flush=True)
    np.save(f'bm_diag_{r1}_{r2}.npy',res.x)

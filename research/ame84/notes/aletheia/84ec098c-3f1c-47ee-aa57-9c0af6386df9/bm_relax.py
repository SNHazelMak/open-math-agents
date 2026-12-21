"""Discovery probe of the class-0 two-copy relaxation (not a proof): V = L L^T (real), U = M M^* (complex),
with penalties for DNN (V>=0), PPT coupling |U_kl| <= V_kl and diag U = diag V, and all four witness tables."""
import numpy as np, time, sys
from scipy.optimize import minimize
import readout as ro
import bm_mix as bm
N,NK=ro.N,ro.NK; TH=ro.THETA; PH=ro.U_PHASE
def readout_terms(L,Mc,tabs,wts):
    f=0; gL=np.zeros_like(L); gM=np.zeros_like(Mc)
    sP=bm.spread(L)
    for key,tw in (('aL',None),('aG',TH)):
        X=sP if tw is None else tw[:,None]*sP
        R=bm.wb(X); e=(R**2).sum(1)-tabs[key]; f+=wts*(e**2).sum()
        g=bm.wb(4*wts*e[:,None]*R)
        if tw is not None: g=tw[:,None]*g
        gL+=bm.spreadT(g)
    sZ=bm.spread(Mc,PH)
    for key,tw in (('bG',None),('bL',TH)):
        X=sZ if tw is None else tw[:,None]*sZ
        t=bm.wb(X.real)+1j*bm.wb(X.imag); e=(abs(t)**2).sum(1)-tabs[key]; f+=wts*(e**2).sum()
        c=bm.wb((e[:,None]*t).real)+1j*bm.wb((e[:,None]*t).imag)
        if tw is not None: c=tw[:,None]*c
        # d/dconj(M) of sum e^2 = 2 * W^dag (e t) * 2 ... use: d(sum e^2) = 4 Re< W^dag(e t), dM >
        gM+=4*wts*(c[ro.LAB]*np.conj(PH)[:,:,None]).sum(axis=1)/4
    return f,gL,gM
def penalty(L,Mc,mu):
    V=L@L.T; U=Mc@Mc.conj().T
    aU=np.abs(U)
    viol=np.maximum(aU-V,0); np.fill_diagonal(viol,0)
    neg=np.maximum(-V,0)
    dg=np.diag(U).real-np.diag(V)
    f=mu*((viol**2).sum()+(neg**2).sum()+(dg**2).sum())
    GV=mu*(-2*viol-2*neg); GV[np.diag_indices(NK)]+=-2*mu*dg
    with np.errstate(invalid='ignore',divide='ignore'):
        ph=np.where(aU>0,U/np.maximum(aU,1e-300),0)
    GU=mu*2*viol*ph; GU[np.diag_indices(NK)]+=2*mu*dg
    # f(V(L)) : grad_L = 2 GV L ; f(U(M)): grad wrt conj(M) direction = 2 GU M (GU hermitian-ized)
    GU=(GU+GU.conj().T)/2; GV=(GV+GV.T)/2
    return f,2*GV@L,2*GU@Mc
def obj(x,tabs,r1,r2,mu):
    L=x[:NK*r1].reshape(NK,r1); m=x[NK*r1:].reshape(2,NK,r2); Mc=m[0]+1j*m[1]
    f1,gL1,gM1=readout_terms(L,Mc,tabs,1.0)
    f2,gL2,gM2=penalty(L,Mc,mu)
    gM=gM1+gM2
    return f1+f2,np.concatenate([(gL1+gL2).reshape(-1),gM.real.reshape(-1),gM.imag.reshape(-1)])
if __name__=='__main__':
    w=np.load('witness_class0_float.npz'); tabs={k:w[k] for k in ('aL','aG','bL','bG')}
    r1,r2,it,mu=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
    rng=np.random.default_rng(1)
    x=rng.normal(size=NK*(r1+2*r2))*1e-3
    # gradient check on a small random point
    d=rng.normal(size=x.size); h=1e-6
    fp,_=obj(x+h*d,tabs,r1,r2,mu); fm,_=obj(x-h*d,tabs,r1,r2,mu); f0,g0=obj(x,tabs,r1,r2,mu)
    print('grad check',(fp-fm)/(2*h),g0@d,flush=True)
    # warm start from genuine mixture if available
    try:
        xm=np.load('bm_mix_r16_all.npy'); r=16
        a,b=xm[:NK*r].reshape(NK,r),xm[NK*r:].reshape(NK,r)
        P=a*a+b*b; Z=(a*a-b*b)+2j*a*b
        L0=np.zeros((NK,r1)); L0[:,:min(r,r1)]=P[:,:r1]
        M0=np.zeros((NK,r2),complex); M0[:,:min(r,r2)]=Z[:,:r2]
        x=np.concatenate([L0.reshape(-1),M0.real.reshape(-1),M0.imag.reshape(-1)])+1e-6*rng.normal(size=x.size)
        print('warm start from genuine mixture',flush=True)
    except FileNotFoundError: pass
    t0=time.time()
    res=minimize(obj,x,args=(tabs,r1,r2,mu),jac=True,method='L-BFGS-B',options={'maxiter':it,'maxcor':30,'gtol':1e-16,'ftol':1e-24})
    L=res.x[:NK*r1].reshape(NK,r1); m=res.x[NK*r1:].reshape(2,NK,r2); Mc=m[0]+1j*m[1]
    f1,_,_=readout_terms(L,Mc,tabs,1.0); f2,_,_=penalty(L,Mc,1.0)
    print('r1,r2',r1,r2,'mu',mu,'readout residual',f1,'constraint violation (mu=1)',f2,'iters',res.nit,'time',time.time()-t0,flush=True)
    np.save(f'bm_relax_{r1}_{r2}.npy',res.x)

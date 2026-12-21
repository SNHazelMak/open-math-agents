"""Discovery probe: is the witness class-0 data (a_L,a_G,b_L,b_G) a mixture of *genuine* class-0 data
P=|z|^2, Z=z^2 of r sector vectors z^(j) (not required to be AME)?  If yes, no relaxation built only
from class-0 moments (V,U,DNN,|U|<=V, diag U = diag V) can exclude the witness."""
import numpy as np, time, sys
from scipy.optimize import minimize
import readout as ro
N,NK=ro.N,ro.NK; H=ro.H; LAB=ro.LAB; TH=ro.THETA; PH=ro.U_PHASE
def wb(M):
    r=M.shape[1]; t=M.reshape(16,16,16,16,r)
    for ax in range(4):
        t=np.moveaxis(np.tensordot(H,t,axes=([1],[ax])),0,ax)
    return t.reshape(N,r)
def spread(M,ph=None):
    out=np.zeros((N,M.shape[1]),dtype=M.dtype if ph is None else complex)
    if ph is None: out[LAB.reshape(-1)]=np.repeat(M,4,axis=0)/4
    else: out[LAB.reshape(-1)]=(M[:,None,:]*ph[:,:,None]/4).reshape(-1,M.shape[1])
    return out
def spreadT(M,ph=None):
    if ph is None: return M[LAB].sum(axis=1)/4
    return (M[LAB]*ph[:,:,None]).sum(axis=1)/4
def objective(x,tabs,r,wts):
    a,b=x[:NK*r].reshape(NK,r),x[NK*r:].reshape(NK,r)
    P=a*a+b*b; Z=(a*a-b*b)+2j*a*b
    f=0; gP=np.zeros((NK,r)); gZ=np.zeros((NK,r),complex)
    sP=spread(P)
    for key,M,tw in (('aL',sP,None),('aG',TH[:,None]*sP,TH)):
        R=wb(M); e=(R**2).sum(1)-tabs[key]; f+=wts[key]*(e**2).sum()
        g=wb(4*wts[key]*e[:,None]*R)
        if tw is not None: g=tw[:,None]*g
        gP+=spreadT(g)
    sZ=spread(Z,PH)
    for key,M,tw in (('bG',sZ,None),('bL',TH[:,None]*sZ,TH)):
        t=wb(M.real)+1j*wb(M.imag); e=(abs(t)**2).sum(1)-tabs[key]; f+=wts[key]*(e**2).sum()
        c=wb((wts[key]*e[:,None]*np.conj(t)).real)+1j*wb((wts[key]*e[:,None]*np.conj(t)).imag)
        if tw is not None: c=tw[:,None]*c
        c=spreadT(c,PH)  # W^T (e conj t)
        gZ+=4*c          # df = Re(sum gZ dZ)
    gR=gZ.real; gI=-gZ.imag
    ga=2*a*gP+2*a*gR+2*b*gI; gb=2*b*gP-2*b*gR+2*a*gI
    return f,np.concatenate([ga.reshape(-1),gb.reshape(-1)])
def run(tabs,r,seed,maxiter,wts):
    rng=np.random.default_rng(seed)
    x0=rng.normal(size=2*NK*r)/np.sqrt(NK*r)
    res=minimize(objective,x0,args=(tabs,r,wts),jac=True,method='L-BFGS-B',
                 options={'maxiter':maxiter,'maxcor':30,'gtol':1e-14,'ftol':1e-22})
    return res
if __name__=='__main__':
    w=np.load('witness_class0_float.npz'); tabs={k:w[k] for k in ('aL','aG','bL','bG')}
    r=int(sys.argv[1]); it=int(sys.argv[2]); which=sys.argv[3] if len(sys.argv)>3 else 'all'
    wts={k:(1.0 if (which=='all' or k in which.split(',')) else 0.0) for k in tabs}
    t0=time.time()
    # quick gradient check
    rng=np.random.default_rng(9); x=rng.normal(size=2*NK*2)/100; d=rng.normal(size=x.size)
    f0,g0=objective(x,tabs,2,wts); f1,_=objective(x+1e-6*d,tabs,2,wts)
    print('grad check',(f1-f0)/1e-6,g0@d,flush=True)
    res=run(tabs,r,0,it,wts)
    x=res.x; a,b=x[:NK*r].reshape(NK,r),x[NK*r:].reshape(NK,r)
    f,_=objective(x,tabs,r,{k:1.0 for k in tabs})
    print('weights',wts,'r',r,'final weighted f',res.fun,'all-table residual',f,'iters',res.nit,'time',time.time()-t0,flush=True)
    np.save(f'bm_mix_r{r}_{which}.npy',x)

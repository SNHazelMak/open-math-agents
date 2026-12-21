"""Burer-Monteiro primal probe (discovery only): find V = L L^T >= 0 on the 8192 orbit weights
with class-0 readouts equal to the witness tables a_L, a_G (individually per label)."""
import numpy as np, time, sys
from scipy.optimize import minimize
import readout as ro
N,NK=ro.N,ro.NK
H=ro.H
def walsh_batch(M):  # M: (N, r)
    r=M.shape[1]; t=M.reshape(16,16,16,16,r)
    for ax in range(4):
        t=np.moveaxis(np.tensordot(H,t,axes=([1],[ax])),0,ax)
    return t.reshape(N,r)
LAB=ro.LAB; TH=ro.THETA
def Jb(L):
    out=np.zeros((N,L.shape[1])); out[LAB.reshape(-1)]=np.repeat(L,4,axis=0)/4; return out
def JTb(M): return M[LAB].sum(axis=1)/4
def run(tabs,r=16,seed=0,maxiter=3000,dnn=False):
    aL,aG=tabs
    rng=np.random.default_rng(seed)
    L0=rng.normal(size=(NK,r))/np.sqrt(NK*r)
    def f(x):
        L=x.reshape(NK,r)
        JL=Jb(L)
        RL=walsh_batch(JL); RG=walsh_batch(TH[:,None]*JL)
        eL=(RL**2).sum(1)-aL; eG=(RG**2).sum(1)-aG
        val=(eL**2).sum()+(eG**2).sum()
        gL=JTb(walsh_batch(4*eL[:,None]*RL)); gG=JTb(TH[:,None]*walsh_batch(4*eG[:,None]*RG))
        return val,(gL+gG).reshape(-1)
    res=minimize(f,L0.reshape(-1),jac=True,method='L-BFGS-B',options={'maxiter':maxiter,'maxcor':30,'gtol':1e-14,'ftol':1e-20})
    L=res.x.reshape(NK,r)
    return res.fun,L
if __name__=='__main__':
    w=np.load('witness_class0_float.npz')
    r=int(sys.argv[1]) if len(sys.argv)>1 else 16
    for seed in range(3):
        t0=time.time()
        val,L=run((w['aL'],w['aG']),r=r,seed=seed)
        print('seed',seed,'rank',r,'residual',val,'time',time.time()-t0,flush=True)
        np.save(f'bm_V_seed{seed}_r{r}.npy',L)

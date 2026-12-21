"""Kelley cutting planes (discovery) for the Gamma-invariant class-0 relaxation with DNN.
LP: min t  s.t. g_i . v + t >= 0 (eigenvector cuts, valid for PSD blocks), readouts = targets, v >= 0, v = v^T.
If t* > 0 the LP (hence the SDP) is infeasible; the LP duals give a certificate."""
import numpy as np, pickle, time, sys
import scipy.sparse as sps
from scipy.optimize import linprog
import invariant as inv, ap_v
NK=8192; SC=float(NK)**2
def run(targets_fn=None,iters=200,ncut=4,log=print,tag='V'):
    t0=time.time(); O=inv.Orbitals()
    B=pickle.load(open('blocks.pkl','rb')); CC=pickle.load(open('char_classes.pkl','rb'))['classes']
    RC=pickle.load(open('readout_coeffs.pkl','rb'))
    import sdp_class0 as sc
    tg=sc.witness_targets(RC) if targets_fn is None else targets_fn(O,RC)
    VB=ap_v.VBlocks(O,B,CC,'V')
    R=np.vstack([RC['L'][1],RC['G'][1]])/SC; alpha=np.concatenate([tg['L'],tg['G']])
    nr=np.linalg.norm(R,axis=1); keep=nr>0; R=R[keep]/nr[keep,None]; alpha=alpha[keep]/nr[keep]
    n=O.n
    rep=np.array([r for r,_ in O.orep]); l0=np.array([l for _,l in O.orep]); tid,_,_=O.lookup(l0,rep)
    sym=[(i,tid[i]) for i in range(n) if tid[i]>i]
    Sy=sps.lil_matrix((len(sym),n+1))
    for k,(i,j) in enumerate(sym): Sy[k,i]=1; Sy[k,j]=-1
    Aeq=sps.vstack([sps.hstack([sps.csr_matrix(R),sps.csr_matrix((R.shape[0],1))]),Sy.tocsr()]).tocsr()
    beq=np.concatenate([alpha,np.zeros(len(sym))])
    cuts=[]
    c=np.zeros(n+1); c[-1]=1
    bounds=[(0,None)]*n+[(-1e3,None)]
    hist=[]
    for it in range(iters):
        if cuts:
            G=np.array(cuts); Aub=sps.csr_matrix(np.hstack([-G,-np.ones((len(G),1))])); bub=np.zeros(len(G))
        else: Aub=None; bub=None
        res=linprog(c,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=bounds,method='highs')
        if res.status!=0: log('LP status',res.status,res.message); return res,cuts,None
        v=res.x[:n]; t=res.x[-1]
        blocks=VB.forward(v); newc=0; mins=[]
        for M,m,b in zip(VB.mats,VB.m,blocks):
            b=(b+b.T)/2; ev,U=np.linalg.eigh(b); mins.append(ev[0])
            for k in range(min(ncut,m)):
                if ev[k]<-1e-9*max(1,abs(ev).max()):
                    u=U[:,k]; g=M.T@np.outer(u,u).reshape(-1); g/=np.linalg.norm(g); cuts.append(g); newc+=1
        hist.append((t,min(mins)))
        log(f'it {it} LP t* {t:.6e} min block eig {min(mins):.3e} cuts {len(cuts)} new {newc} [{time.time()-t0:.0f}s]')
        if t>1e-9: log('LP infeasible with cuts: t*>0'); return res,cuts,v
        if newc==0: log('no negative eigenvalues: LP point is PSD-feasible'); return res,cuts,v
    return res,cuts,v
if __name__=='__main__':
    res,cuts,v=run(iters=int(sys.argv[1]),ncut=int(sys.argv[2]),log=lambda *a:print(*a,flush=True))
    pickle.dump(dict(cuts=np.array(cuts),v=v,x=res.x if res is not None else None),open('kelley_V.pkl','wb'))

"""Spectral-bundle search for a dual certificate excluding given class-0 witness tables
(V-only relaxation: PSD moment matrix of orbit weights P, readouts a_L, a_G).  Discovery only."""
import numpy as np, time, sys
import scipy.sparse.linalg as sla
import cvxpy as cp
import readout as ro

N,NK=ro.N,ro.NK
def J(P):  return ro.spread(P)
def JT(v): return v[ro.LAB].sum(axis=1)/4
F=ro.walsh
TH=ro.THETA
def WL(P): return F(J(P))
def WLT(u): return JT(F(u))
def WG(P): return F(TH*J(P))
def WGT(u): return JT(TH*F(u))

class Problem:
    def __init__(self,tabs,classes):
        self.fams=[]
        for fam,(W,WT) in (('L',(WL,WLT)),('G',(WG,WGT))):
            comp=classes[fam]; tab=tabs[fam]
            ids=np.unique(comp[comp>=0])
            alpha=np.array([tab[comp==i].sum() for i in ids])
            members=[np.flatnonzero(comp==i) for i in ids]
            self.fams.append(dict(name=fam,W=W,WT=WT,comp=comp,ids=ids,alpha=alpha,members=members))
        self.nvar=sum(len(f['ids']) for f in self.fams)
        self.alpha=np.concatenate([f['alpha'] for f in self.fams])
    def split(self,y):
        out=[];s=0
        for f in self.fams:
            out.append(y[s:s+len(f['ids'])]); s+=len(f['ids'])
        return out
    def op(self,y):
        ys=self.split(y); weights=[]
        for f,yy in zip(self.fams,ys):
            wv=np.zeros(N); 
            for i,m in enumerate(f['members']): wv[m]=yy[i]
            weights.append(wv)
        def mv(v):
            v=np.asarray(v).reshape(-1)
            out=np.zeros(NK)
            for f,wv in zip(self.fams,weights):
                out+=f['WT'](wv*f['W'](v))
            return out
        return sla.LinearOperator((NK,NK),matvec=mv,dtype=float)
    def proj(self,Q):
        mats=[]
        for f in self.fams:
            R=np.stack([f['W'](Q[:,j]) for j in range(Q.shape[1])],axis=1)
            for m in f['members']:
                X=R[m]; mats.append(X.T@X)
        return mats

def bundle(prob,R=50.0,iters=60,k=12,qmax=400,seed=0,log=print):
    rng=np.random.default_rng(seed)
    Q=np.linalg.qr(rng.normal(size=(NK,k)))[0]
    best=(-np.inf,None)
    for it in range(iters):
        mats=prob.proj(Q); q=Q.shape[1]
        y=cp.Variable(prob.nvar); t=cp.Variable()
        S=sum(y[i]*mats[i] for i in range(prob.nvar))
        S=(S+S.T)/2
        cons=[S>>t*np.eye(q), prob.alpha@y==-1, y<=R, y>=-R]
        pr=cp.Problem(cp.Maximize(t),cons)
        pr.solve(solver=cp.CLARABEL)
        ub=t.value; yv=y.value
        A=prob.op(yv)
        vals,vecs=sla.eigsh(A,k=k,which='SA',tol=1e-8,maxiter=5000)
        lam=vals.min()
        if lam>best[0]: best=(lam,yv.copy())
        log(f'it {it} q {q} restricted-ub {ub:.6g} true lambda_min {lam:.6g}')
        if lam>1e-7: break
        if ub< -1e-7: break
        Q=np.linalg.qr(np.hstack([Q,vecs]))[0]
        if Q.shape[1]>qmax:
            # compress: keep span of eigenvectors of restricted matrix with smallest values
            Sm=sum(yv[i]*mats[i] for i in range(prob.nvar))
            ev,V=np.linalg.eigh((Sm+Sm.T)/2)
            Q=np.linalg.qr(np.hstack([Q[:,:q]@V[:,:qmax//2],vecs]))[0]
    return best,ub

if __name__=='__main__':
    w=np.load('witness_class0_float.npz'); C=np.load('label_classes.npz')
    prob=Problem({'L':w['aL'],'G':w['aG']},{'L':C['L'],'G':C['G']})
    print('variables',prob.nvar)
    R=float(sys.argv[1]) if len(sys.argv)>1 else 50.0
    t0=time.time()
    best,ub=bundle(prob,R=R,log=lambda s:print(s,f'[{time.time()-t0:.0f}s]',flush=True))
    print('best lambda_min',best[0],'last restricted ub',ub)
    np.save('bundle_V_best_y.npy',best[1])

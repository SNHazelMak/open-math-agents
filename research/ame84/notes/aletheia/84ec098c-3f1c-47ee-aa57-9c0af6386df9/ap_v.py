"""Alternating projections (discovery) for the Gamma-invariant class-0 V-block with DNN:
C1 = {X PSD} (via exact A-character blocks), C2 = {v >= 0, class readouts = targets}.
A positive limiting gap yields a separating PSD matrix S = P - Q (certificate candidate)."""
import numpy as np, pickle, time, sys
import scipy.sparse as sps
import invariant as inv
NK=8192
class VBlocks:
    def __init__(self,O,B,CC,kind='V'):
        P=np.load('gamma_TP.npy',mmap_mode='r')
        import blocks as bl
        PA,SA,nb=bl.load_A()
        stab=np.array([np.sum(PA[:,k]==k) for k in range(NK)])
        self.reps=[];self.mats=[];self.cs=[];self.m=[]
        key='blocksV' if kind=='V' else 'blocksU'
        for r,js in CC.items():
            bb=B[key][r]; m=len(bb)
            if m==0: continue
            d=1/np.sqrt(stab[bb]); D=np.outer(d,d).reshape(-1)
            if kind=='V':
                M=sps.diags(D)@B['BV'][B['offV'][r]:B['offV'][r]+m*m]
            else:
                sl=slice(B['offU'][r],B['offU'][r]+m*m)
                M=(sps.diags(D)@B['BUr'][sl],sps.diags(D)@B['BUi'][sl])
            self.reps.append(r); self.mats.append(M); self.cs.append(len(js)); self.m.append(m)
        size,_=O.sizes(); self.w=size
    def forward(self,x):
        return [ (M@x).reshape(m,m) for M,m in zip(self.mats,self.m)]
    def adjoint(self,blocks):
        out=np.zeros(len(self.w))
        for M,c,b in zip(self.mats,self.cs,blocks): out+=c*(M.T@b.reshape(-1))
        return out/self.w
def proj_psd(blocks):
    out=[];neg=0
    for b in blocks:
        b=(b+b.T)/2; ev,V=np.linalg.eigh(b); neg+=np.sum(np.minimum(ev,0)**2)
        out.append((V*np.maximum(ev,0))@V.T)
    return out,neg
def proj_C2(x,R,alpha,w,iters=100):
    """min sum w (v-x)^2  s.t. R v = alpha, v >= 0  (semismooth Newton on the dual)."""
    lam=np.zeros(R.shape[0]); Wi=1/w
    for it in range(iters):
        z=x+Wi*(R.T@lam); v=np.maximum(z,0); r=R@v-alpha
        if np.max(np.abs(r))<1e-13*max(1,np.max(np.abs(alpha))): break
        act=(z>0).astype(float)
        J=(R*(Wi*act))@R.T+1e-14*np.eye(R.shape[0])
        lam-=np.linalg.solve(J,r)
    return v
if __name__=='__main__':
    t0=time.time(); O=inv.Orbitals()
    B=pickle.load(open('blocks.pkl','rb')); CC=pickle.load(open('char_classes.pkl','rb'))['classes']
    RC=pickle.load(open('readout_coeffs.pkl','rb'))
    import sdp_class0 as sc
    tg=sc.witness_targets(RC)
    SC=float(NK)**2
    VB=VBlocks(O,B,CC,'V')
    # isometry check
    rng=np.random.default_rng(0); x=rng.normal(size=O.n)
    rep=np.array([r for r,_ in O.orep]); l0=np.array([l for _,l in O.orep]); tid,_,_=O.lookup(l0,rep)
    x=(x+x[tid])/2
    bl_=VB.forward(x); n1=sum(c*np.sum(b*b) for c,b in zip(VB.cs,bl_)); n2=np.sum(VB.w*x*x)
    print('isometry check',n1/n2,' adjoint check',np.max(np.abs(VB.adjoint(bl_)-x)),flush=True)
    R=np.vstack([RC['L'][1],RC['G'][1]])/SC; alpha=np.concatenate([tg['L'],tg['G']])
    # rescale rows
    nr=np.linalg.norm(R,axis=1); keep=nr>0; R=R[keep]/nr[keep,None]; alpha=alpha[keep]/nr[keep]
    w=VB.w
    x=proj_C2(np.zeros(O.n),R,alpha,w)
    its=int(sys.argv[1]) if len(sys.argv)>1 else 500
    # Dykstra
    p=np.zeros(O.n); q=np.zeros(O.n); y=x.copy()
    for it in range(its):
        bl_,neg=proj_psd(VB.forward(y+p)); P_=VB.adjoint(bl_); p=y+p-P_
        Q_=proj_C2(P_+q,R,alpha,w); q=P_+q-Q_; y=Q_
        gap=np.sqrt(np.sum(w*(P_-Q_)**2))
        if it%20==0 or it==its-1:
            print(f'it {it} gap {gap:.3e} neg-part {np.sqrt(neg):.3e} |P| {np.sqrt(np.sum(w*P_**2)):.3e} t {time.time()-t0:.0f}s',flush=True)
    np.savez('ap_V.npz',P=P_,Q=Q_)

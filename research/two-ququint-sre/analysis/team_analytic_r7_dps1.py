"""Team analytic r7: DPS level-1 (symmetric 4-copy) relaxation of the l0-perp local variance.
V(psi) = sum_{z in l0perp, z!=0} (|c(z)|^2 - t)^2 is a bidegree-(4,4) form after homogenisation
V_h = sum_z (|<psi|O_z|psi>|^4 - 2t |<psi|O_z|psi>|^2 |psi|^4 + t^2 |psi|^8).
The relaxation value is lambda_min of Pi_sym H Pi_sym on Sym^4(C^25). Floating point only."""
import os, itertools, time
os.environ.setdefault("OMP_NUM_THREADS","4")
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
D=5; N=25; t=1/26; w=np.exp(2j*np.pi/5)
pts=[(a,b) for a in range(5) for b in range(5)]
def Op(u,v):  # returns (perm, phase): (O psi)[perm[x]] = phase[x] psi[x], O|x>=w^{v.x}|x+u>
    perm=np.array([((x[0]+u[0])%5)*5+(x[1]+u[1])%5 for x in pts]); ph=np.array([w**((v[0]*x[0]+v[1]*x[1])%5) for x in pts]); return perm,ph
labels=[(u,v) for u in pts for v in pts if u[0]==0 and not (u==(0,0) and v==(0,0))]
assert len(labels)==124
full=np.indices((N,)*4).reshape(4,-1).T
srt=np.sort(full,axis=1)
key=((srt[:,0]*N+srt[:,1])*N+srt[:,2])*N+srt[:,3]
uk,mid,cnt=np.unique(key,return_inverse=True,return_counts=True)
M=len(uk); print("dim Sym^4 =",M)
sq=np.sqrt(cnt)
def lift(v): return (v[mid]/sq[mid]).reshape((N,)*4)
def proj(T): return np.bincount(mid,weights=T.real.ravel(),minlength=M)/sq+1j*np.bincount(mid,weights=T.imag.ravel(),minlength=M)/sq
ops=[]
for (u,v) in labels:
    p,ph=Op(u,v); inv=np.argsort(p)
    # O as matrix: O[p[x],x]=ph[x]; O^dag[x,p[x]]=conj(ph[x])
    Om=np.zeros((N,N),complex); Om[p,np.arange(N)]=ph; ops.append(Om)
def apply1(T,A,ax): return np.moveaxis(np.tensordot(A,T,axes=([1],[ax])),0,ax)
def matvec(v):
    T=lift(v); out=np.zeros_like(T)
    for Om in ops:
        Od=Om.conj().T
        X=apply1(apply1(apply1(apply1(T,Om,0),Om,1),Od,2),Od,3); out+=X
        Y=apply1(apply1(T,Om,0),Od,1); out+=-2*t*Y
    out+=124*t*t*T
    return proj(out)
op=LinearOperator((M,M),matvec=matvec,dtype=complex)
t0=time.time()
rng=np.random.default_rng(0)
# sanity: product state psi^{x4}
psi=rng.normal(size=N)+1j*rng.normal(size=N); psi/=np.linalg.norm(psi)
P4=np.einsum('a,b,c,d->abcd',psi,psi,psi,psi); vs=proj(P4)  # coordinates (P4 symmetric)
print("check <psi4|H|psi4> =",np.vdot(vs,matvec(vs)).real, " norm",np.linalg.norm(vs))
from engine.core import char
c=char(psi); q=np.abs(c)**2; mask=np.array([[a//5==0 for b in range(25)] for a in range(25)]); mask[0,0]=False
print("direct V =",((q[mask]-t)**2).sum())
vals=eigsh(op,k=4,which='SA',tol=1e-9,maxiter=3000)[0]
print("lowest eigenvalues of Pi H Pi on Sym^4:",vals, " time",round(time.time()-t0,1),"s")

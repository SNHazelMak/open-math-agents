"""Team analytic r7: multistart LM (analytic Jacobian) for V_l0 = sum_{z in l0perp\\0}(|c(z)|^2-1/26)^2.
Floating point only (an upper bound on V*, NOT a lower bound)."""
import os
os.environ["OMP_NUM_THREADS"]="1"
import numpy as np, time
from multiprocessing import Pool
from scipy.optimize import least_squares
t=1/26; w=np.exp(2j*np.pi/5); N=25
pts=[(a,b) for a in range(5) for b in range(5)]
labels=[(u,v) for u in pts for v in pts if u[0]==0 and not (u==(0,0) and v==(0,0))]
# keep one of each +-z pair (|c(-z)|=|c(z)|), weight 2
half=[]; seen=set()
for (u,v) in labels:
    m=(((-u[0])%5,(-u[1])%5),((-v[0])%5,(-v[1])%5))
    if m in seen: continue
    seen.add((u,v)); half.append((u,v))
O=[]
for (u,v) in half:
    Om=np.zeros((N,N),complex)
    for i,x in enumerate(pts): Om[((x[0]+u[0])%5)*5+(x[1]+u[1])%5,i]=w**((v[0]*x[0]+v[1]*x[1])%5)
    O.append(Om)
O=np.array(O)
def fj(x):
    psi=x[:N]+1j*x[N:]; n2=np.vdot(psi,psi).real
    Op=O@psi; c=Op@psi.conj()   # c = psi^H O psi
    q=np.abs(c)**2
    res=np.r_[np.sqrt(2)*(q/n2**2-t), 10*(n2-1)]
    # dc/dpsi (wirtinger): d c = dpsi^H O psi + psi^H O dpsi
    g1=O@psi  # coefficient of conj(dpsi)
    g2=np.einsum('i,zij->zj',psi.conj(),O)  # coefficient of dpsi
    # dq = 2Re(conj(c) dc); dc for real perturbation dx (re) : dpsi=dx -> dc = g1.conj? careful
    # dc = sum_i conj(dpsi_i) g1_i + g2_i dpsi_i
    Jre=2*np.real(np.conj(c)[:,None]*(g1+g2)); Jim=2*np.real(np.conj(c)[:,None]*(-1j*g1+1j*g2))
    Jq=np.hstack([Jre,Jim])/n2**2 - 4*(q/n2**3)[:,None]*np.r_[psi.real,psi.imag][None,:]*1.0
    J=np.vstack([np.sqrt(2)*Jq, 20*np.r_[psi.real,psi.imag][None,:]])
    return res,J
def V(x):
    r,_=fj(x); return float((r[:-1]**2).sum())
def job(seed):
    rng=np.random.default_rng(seed); best=(9,None); t0=time.time(); n=0
    while time.time()-t0<480:
        x0=rng.normal(size=2*N); x0/=np.linalg.norm(x0)
        if best[1] is not None and n%2: x0=best[1]+0.08*rng.normal(size=2*N)
        r=least_squares(lambda x:fj(x)[0],x0,jac=lambda x:fj(x)[1],method='lm',xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=3000)
        v=V(r.x); n+=1
        if v<best[0]: best=(v,r.x)
    return best[0],best[1],n
if __name__=="__main__":
    x=np.random.default_rng(5).normal(size=50); x/=np.linalg.norm(x)
    r,J=fj(x); e=1e-6*np.random.default_rng(6).normal(size=50)
    print("jac check", np.abs((fj(x+e)[0]-r)-J@e).max())
    with Pool(4) as p: out=p.map(job,range(4))
    out.sort(key=lambda o:o[0])
    for v,_,n in out: print("best V = %.6e over %d LM runs"%(v,n))
    np.save("analysis/team_analytic_r7_lmbest.npy",out[0][1])

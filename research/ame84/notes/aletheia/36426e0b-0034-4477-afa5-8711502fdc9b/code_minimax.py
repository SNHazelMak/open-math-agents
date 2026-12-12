"""Explore only the small encoded intersection; no SDP or unrestricted bound."""
from model import *
from scipy.optimize import minimize
from scipy.linalg import null_space

def operators_cut():
    ms=[];lists=[]
    for c in CUTS:
        ids=[]
        for a,b in normalizer(c):
            if a or b:
                m=logical(a,b)
                nz=m.flat[np.flatnonzero(m)[0]]
                if nz.real<0 or nz.imag<0:m=-m
                i=next((i for i,n in enumerate(ms) if np.array_equal(n,m)),len(ms))
                if i==len(ms):ms.append(m)
                ids.append(i)
        lists.append(ids)
    W=np.zeros((len(CUTS),len(ms)))
    for i,ls in enumerate(lists):
        np.add.at(W[i],ls,1)
    return np.array(ms),W

def eigbasis():
    E=np.array([encode(x) for x in np.eye(8)]).T
    U=E.conj().T@np.array([sym(x) for x in E.T]).T
    return null_space(U+1j*np.eye(8),rcond=1e-8)

def run(n=100):
    mats,W=operators_cut()
    Q=eigbasis()
    R=Q.conj().T@mats@Q
    print("operator and cut counts", len(R),len(set(map(tuple,W))),"sector",Q.shape)
    rng=np.random.default_rng(42); results=[]
    def fg(p):
        x=p[:4]+1j*p[4:8];b=R@x;l=(b@x.conj()).real; f=W@(l*l)
        v=(W*(4*l))@b
        return p[-1]-f,np.c_[-v.real,-v.imag, np.ones(35)]
    for _ in range(n):
        v=rng.normal(size=8);v/=np.linalg.norm(v)
        res=minimize(lambda x:x[-1],np.r_[v,.5],jac=lambda x:np.r_[np.zeros(8),1], method='SLSQP',
                     constraints=[dict(type='eq',fun=lambda p:p[:8]@p[:8]-1,jac=lambda p:np.r_[2*p[:8],0]),
                                  dict(type='ineq',fun=lambda p:fg(p)[0],jac=lambda p:fg(p)[1])],
                     options=dict(ftol=5e-14,maxiter=300))
        p=res.x;v=p[:4]+1j*p[4:8];v/=np.linalg.norm(v);err=np.sqrt(np.max(W@abs((R@v)@v.conj())**2))
        results.append(err)
        if err<2*np.sqrt(3)-3-1e-6:
            print("COUNTEREXAMPLE candidate",err,tuple(Q@v));break
    print("endpoints",Counter(np.round(results,7)))

if __name__=="__main__":
    run()

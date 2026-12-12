"""First- and second-order tests on the full sphere, not just on the model."""
from model import *
from scipy.optimize import linprog
from scipy.linalg import null_space

def gradients(s):
    gg=[]; q=[]
    for c in CUTS:
        m=flat(s,c); r=m@m.conj().T
        x=256*np.vdot(r,r).real; q.append(x-1)
        gg.append(4*(256*undo(r@m,c)-x*s))
    return np.array(gg),np.array(q)

def weights(g):
    h=(g.conj()@g.T).real
    w,v=np.linalg.eigh(h)
    keep=w>1e-10
    print("Gram",np.round(w[keep],7), "rank",sum(keep))
    A=np.vstack([np.ones(len(g)),v[:,keep].T])
    opt=linprog(np.r_[np.zeros(len(g)),-1],A_ub=np.c_[-np.eye(len(g)),np.ones(len(g))],
                b_ub=np.zeros(len(g)),A_eq=np.c_[A,np.zeros(len(A))],b_eq=np.r_[1.,np.zeros(len(A)-1)],method='highs')
    assert opt.success
    w=opt.x[:-1]; print("KKT min/max weights",w.min(),w.max(),"residual",np.linalg.norm(w@g))
    return w

def repeated(g):
    reps=[]
    for i,a in enumerate(g):
        j=next((j for j,x in enumerate(reps) if np.linalg.norm(g[x[0]]-a)<1e-5),None)
        if j is None:reps.append([i])
        else:reps[j].append(i)
    print("distinct tangent gradients:",[(len(r),CUTS[r[0]]) for r in reps])
    return reps

def sphere2(s,v):
    # Acceleration -||v||² s on unit sphere. Outputs second derivatives (not Taylor coefficients).
    out=[]
    for c in CUTS:
        m=flat(s,c); n=flat(v,c); r=m@m.conj().T
        e=n@m.conj().T; dr=e+e.conj().T
        out.append(512*(np.vdot(dr,dr).real+2*np.vdot(r,n@n.conj().T).real
                        -2*np.vdot(r,r).real*np.vdot(v,v).real))
    return np.array(out)

if __name__=="__main__":
    for s in (np.load(SOURCE).ravel(),encode(vals())):
        s=s/np.linalg.norm(s);print("source norm",np.linalg.norm(s))
        g,q=gradients(s)
        print("f min/max",q.min(),q.max(),"error",np.sqrt(q.max()))
        w=weights(g); repeated(g)
    val=vals(); basis=np.array([encode(x) for x in np.eye(8)]).T
    t=basis.conj().T@np.array([sym(x) for x in basis.T]).T
    print("twist on code: leakage",np.linalg.norm(np.abs(t).sum(0)-1),"eigenvalues",np.round(np.linalg.eigvals(t),3))
    rng=np.random.default_rng(20261212)
    h=[]
    for _ in range(10):
        v=rng.normal(size=len(s))+1j*rng.normal(size=len(s)); v-=np.vdot(s,v)*s
        for a in np.linalg.svd((g.conj()@g.T).real)[2][:np.linalg.matrix_rank((g.conj()@g.T).real,tol=1e-8)]:
            p=a@g; v-=p*(np.vdot(p,v).real/np.vdot(p,p).real)
        v/=np.linalg.norm(v)
        d=sphere2(s,v); h.append([d.min(),d.max(),w@d])
    print("random zero-slope full-space curvature [min,max,weighted] ranges",np.min(h,axis=0),np.max(h,axis=0))

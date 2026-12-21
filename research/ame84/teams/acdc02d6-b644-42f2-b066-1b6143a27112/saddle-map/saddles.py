"""Symmetry-resolved eigenvector following. Run from research/ame84."""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "4"
import argparse
import itertools
import json
import sys
import time
from pathlib import Path
import numpy as np
from scipy.linalg import null_space
from scipy.optimize import minimize
from scipy.special import logsumexp
from threadpoolctl import threadpool_limits

OUT = Path(__file__).resolve().parent
ROOT = Path.cwd()
sys.path[:0] = [str(ROOT), str(next((ROOT / "notes" / "aletheia").glob("36426e0b-*")))]
from engine.core import Problem
import curvature as cv
import model as md
from replay import fit

problem = Problem(8, 4)
T = time.monotonic()
parser = argparse.ArgumentParser()
parser.add_argument("--seconds", type=float, default=7140)
args = parser.parse_args()
rng = np.random.default_rng(728149)
best = float("inf")
beta = 12.
known = {"pass": [], "endpoint": []}

class BudgetReached(Exception):
    pass


def deadline():
    if time.monotonic()-T>=args.seconds:
        raise BudgetReached


def log(event, **details):
    with (OUT / "progress.jsonl").open("a", encoding="utf-8") as f:
        print(json.dumps(dict(event=event, seconds=round(time.monotonic()-T, 3), **details)), file=f)


def unit(x):
    return x / np.linalg.norm(x)


def real(x):
    return np.concatenate([x.real, x.imag], axis=-1)


def cx(r):
    a, b = np.split(r, 2, axis=-1)
    return a + 1j*b


def score(x):
    global best
    y = unit(x).reshape(problem.shape)
    val = problem.metrics(y)["max_err"]
    if val < best:
        best = val
        path = OUT / "best.tmp.npy"
        np.save(path, y)
        os.replace(path, OUT / "best_state.npy")
        log("best", max_err=val)
    return val


words = np.arange(65536)
sites = [[2*(7-i)+j for j in (0, 1)] for i in range(8)]
sections = []
normal = []
for cut in md.CUTS:
    bits = sum([sites[i] for i in cut], [])
    sections.append(cv.section(bits + [b+16 for b in bits]))
    normal.append([a+(b<<16) for a,b in md.normalizer(cut)])
section = cv.section(range(32))


def split(p):
    return int(p) & 65535, int(p) >> 16


def phase(a, b, w):
    return (1j)**((a & b).bit_count() % 4) * (1-2*md.PAR[w & b])


def syndrome(p):
    a,b = split(p)
    return sum(int(cv.pairing(a,b,t,r))<<i for i,(t,r,_) in enumerate(md.GENS))


local_words = []
for i in range(8):
    shift = 2*(7-i)
    for a,b in itertools.product(range(4), repeat=2):
        if a or b:
            p = (a<<shift) + ((b<<shift)<<16)
            local_words.append((p, syndrome(p)))


class Chart:
    """Fixed space of the Pauli symmetries annihilating the syndrome span."""
    def __init__(self, syms):
        self.syms = sorted(set(syms))
        self.n = 8*len(self.syms)
        self.rows = np.arange(self.n)
        self.starts = [split(section[t]) for t in self.syms]
        self.orbits = []
        reps = np.asarray(md.REPS)
        for a,b in self.starts:
            self.orbits.append((reps^a, phase(a,b,reps)))
        self.cuts, ops = [], []
        for c, (sec, ker) in enumerate(zip(sections, normal)):
            for h in self.syms:
                if sec[h] < 0:
                    continue
                for k in ker:
                    p = int(sec[h]) ^ k
                    if p:
                        self.cuts.append(c)
                        ops.append(self.operator(p,h))
        self.cuts = np.array(self.cuts)
        self.ptr = np.r_[0, np.cumsum(np.bincount(self.cuts, minlength=35))][:-1]
        self.ind, self.ph = map(np.array,zip(*ops))
        self.lu = [self.operator(p,h) for p,h in local_words if h in self.syms]

    def operator(self,p,h):
        a,b = split(p)
        indices = np.empty(self.n, int)
        ph = np.empty(self.n, complex)
        for i,(w,src) in enumerate(self.orbits):
            j = self.syms.index(self.syms[i]^h)
            aa,bb = self.starts[j]
            dst = w ^ a ^ aa
            k = j*8 + md.CLS[dst]
            indices[k] = self.rows[i*8:i*8+8]
            ph[k] = src*phase(a,b,w)/(phase(aa,bb,dst)*(1j)**md.PH[dst])
        return indices,ph

    def lift(self,x):
        v = np.zeros(65536, complex)
        for u,(a,b) in zip(x.reshape(-1,8),self.starts):
            v += (md.encode(u)*phase(a,b,words))[words^a]
        return v

    def data(self,x,B,full=True):
        y = self.ph*x[self.ind]
        t = (y@x.conj()).real
        q = np.add.reduceat(t*t,self.ptr)
        z = np.log(weights)+B*q
        L = logsumexp(z)
        w = np.exp(z-L)
        gg = 4*np.add.reduceat(t[:,None]*y,self.ptr,axis=0)
        g = w@gg
        radial = np.vdot(x,g).real
        g -= radial*x
        if not full:
            return L/B,g,q
        p = w[self.cuts]
        Y = real(y)
        G = real(gg)
        H = (Y.T*(8*p))@Y + B*((G.T*w)@G-np.outer(w@G,w@G))
        M = np.zeros((self.n,self.n),complex)
        np.add.at(M,(self.rows[None,:],self.ind),(4*p*t)[:,None]*self.ph)
        H += cv.realify(M)-radial*np.eye(2*self.n)
        generators = [x,1j*x]+[1j*ph*x[ind] for ind,ph in self.lu]
        K = null_space(real(np.array(generators)),rcond=1e-8)
        h,V = np.linalg.eigh(K.T@H@K)
        return L/B,g,q,h,K@V


def check(chart,x,q):
    if q.max() <= (best+4e-14)**2:
        score(chart.lift(x))


def identify(kind,C,x,q,**extra):
    y = unit(C.lift(x))
    val = score(y)
    fingerprint = list(np.sqrt(np.maximum(0,q)))
    for c in itertools.combinations(range(8),3):
        m = md.flat(y,c)
        r = m@m.conj().T
        fingerprint += [np.vdot(r,r).real, np.trace((r@r)@r).real]
    f = np.array(fingerprint)
    entries = known[kind]
    key = next((i for i,old in enumerate(entries) if np.max(abs(old-f))<2e-6),len(entries))
    new = key == len(entries)
    if new:
        entries.append(f)
    log(kind, fingerprint_class=key, new=new, max_err=val,
        near_max_cuts=[md.CUTS[i] for i in np.flatnonzero(q.max()-q<1e-6)],
        fingerprint=f.tolist() if new else None, **extra)
    return new,key


def descend(C,x):
    for B in [beta,60,300,1500,10000,80000,600000]:
        def fg(r):
            deadline()
            v = unit(cx(r))
            L,g,q = C.data(v,B,False)
            check(C,v,q)
            return L,real(g)/np.linalg.norm(r)
        res=minimize(fg,real(x),jac=True,method="L-BFGS-B",
                     options=dict(maxiter=120,ftol=1e-15,gtol=2e-8,maxls=28))
        x=unit(cx(res.x))
    _,g,q=C.data(x,B,False)
    identify("endpoint",C,x,q,beta=B,gradient=float(np.linalg.norm(g)),
             status="annealed endpoint; minimum not certified")


def full_index(x, B):
    """Full sphere horizontal Hessian; Ritz residuals, not an inertia proof."""
    x=unit(x)
    def flat(v,c):
        return problem.flatten(v.reshape(problem.shape),c)
    mats=[]; rhos=[]; gg=[]; q=[]
    for c in problem.cuts:
        m=flat(x,c); r=m@m.conj().T
        mats.append(m); rhos.append(r); q.append(256*np.vdot(r,r).real-1)
        gg.append(1024*problem.unflatten(r@m,c).ravel())
    G=real(np.array(gg))
    z=np.log(weights)+B*np.array(q); w=np.exp(z-logsumexp(z))
    radial=(w@G)@real(x)
    basis=[real(x),real(1j*x)]
    for p,_ in local_words:
        a,b=split(p)
        basis.append(real(1j*(phase(a,b,words)*x)[words^a]))
    A=np.array(basis)
    e,u=np.linalg.eigh(A@A.T); keep=e>1e-9
    A=(u[:,keep].T@A)/np.sqrt(e[keep,None])
    def hess(v):
        vert=A.T@(A@v)
        v=v-vert
        d=cx(v); h=np.zeros_like(d)
        for c,m,r,wc in zip(problem.cuts,mats,rhos,w):
            n=flat(d,c); a=n@m.conj().T
            h+=1024*wc*problem.unflatten((a+a.conj().T)@m+r@n,c).ravel()
        t=G@v
        out=real(h)+B*(G.T@(w*(t-w@t)))-radial*v
        return out-A.T@(A@out)+16*vert
    # A three-term, fully reorthogonalised Krylov projection caps audit time.
    n=2*len(x)
    v=unit(rng.normal(size=n))
    Q=np.empty((48,n))
    diag=[]; off=[]
    for j in range(len(Q)):
        deadline()
        Q[j]=v; z=hess(v); a=z@v; diag.append(a)
        z-=Q[:j+1].T@(Q[:j+1]@z)
        b=np.linalg.norm(z)
        M=np.diag(diag)+np.diag(off,1)+np.diag(off,-1)
        e,U=np.linalg.eigh(M)
        if (j>=11 and e[1]<-1e-5) or j==len(Q)-1 or b<1e-11:
            vectors=[cx(U[:,i]@Q[:j+1]) for i in np.flatnonzero(e< -1e-5)[:3]]
            return dict(negative_lower_bound=int((e< -1e-5).sum()),
                        lowest=e[:4].tolist(),residual=(b*abs(U[-1,:4])).tolist(),
                        krylov_steps=j+1),vectors
        off.append(b); v=z/b


def follow(C,x,d,trial,escape=None):
    x=unit(np.cos(.06)*x+np.sin(.06)*(d if escape is None else escape))
    prev=real(d); crossed=escape is not None
    for step in range(120):
        deadline()
        L,g,q,h,V=C.data(x,beta)
        check(C,x,q)
        i=int(np.argmax(abs(V.T@prev))) if not crossed or escape is not None else 0
        mode=V[:,i]*np.sign((V[:,i]@prev) or 1)
        if h[i]<-.015:
            crossed=True
        if crossed and np.linalg.norm(g)<1e-7:
            idx=int((h<-1e-6).sum())
            new,key=identify("pass",C,x,q,trial=trial,smooth_energy=L,index_in_chart=idx,
                             chart_syndromes=C.syms,negative_curvatures=h[h<0].tolist(),
                             gradient=float(np.linalg.norm(g)))
            if new and idx:
                audits.append((C.syms,x.copy(),cx(V[:,0]),key))
            if new and idx:
                for sign in (-1,1):
                    descend(C,unit(x+sign*.08*cx(V[:,0])))
            return
        coeff=V.T@real(g)
        move=-coeff/np.maximum(abs(h),.12)
        if crossed:
            move[i]*=-1
        else:
            # Walk uphill even at positive curvature with a vanishing directional derivative.
            move[i]=np.sign(V[:,i]@mode)*max(.035,min(.09,abs(move[i])))
        p=V@move
        x=unit(x+cx(p)*min(1,(.11 if not crossed else .06)/max(np.linalg.norm(p),1e-14)))
        prev=mode
    log("unconverged",trial=trial,gradient=float(np.linalg.norm(g)),lowest=float(h[0]),crossed=crossed)


def refine(syms,x,axis,key):
    C=Chart(syms)
    stats,modes=full_index(C.lift(x),beta)
    log("index_audit",fingerprint_class=key,**stats)
    if stats["negative_lower_bound"]<2 or len(syms)>=8:
        return
    for v in modes:
        # Pick an occupied symmetry block outside the parent chart. Projecting
        # on stabilizer signs retains every logical coordinate of that block.
        h=0
        for i,(a,b,k) in enumerate(md.GENS):
            op=((1j)**(-k)) * ((1-2*md.PAR[words&b])*v)[words^a]
            sign=1 if np.vdot(v,op).real>=0 else -1
            if sign<0: h|=1<<i
            v=(v+sign*op)*.5
        if h in syms: continue
        new=Chart(syms+[s^h for s in syms])
        xx=np.zeros(new.n,complex); dd=xx.copy(); side=xx.copy()
        for i,s in enumerate(syms):
            j=new.syms.index(s)
            xx[8*j:8*j+8]=x[i*8:i*8+8]
            dd[8*j:8*j+8]=axis[i*8:i*8+8]
        # In the enlarged fixed space, use the actual unstable transverse
        # mode rather than the noisy Ritz vector which selected its syndrome.
        _,_,_,e,V=new.data(xx,beta)
        outside=np.repeat([s not in syms for s in new.syms],8)
        weights_out=np.sum(V[np.r_[outside,outside],:]**2,axis=0)
        candidates=np.flatnonzero((e< -1e-5)&(weights_out>.5))
        if len(candidates):
            side=cx(V[:,candidates[0]])
            log("transverse_branch",parent=key,syndrome=h,curvature=float(e[candidates[0]]))
            follow(new,xx,dd,f"transverse-{key}",escape=side)
            return


def run():
    global weights,best
    if (OUT/"best_state.npy").exists() and (OUT/"progress.jsonl").exists():
        for line in (OUT/"progress.jsonl").read_text().splitlines():
            try: rec=json.loads(line)
            except ValueError: continue
            if rec.get("event")=="best": best=min(best,rec["max_err"])
    log("start",budget=args.seconds)
    s=unit(np.load(ROOT/"evo"/"best_state.npy",allow_pickle=False).ravel())
    score(s)
    shared=OUT.parent/"shared_best.npy"
    if shared.exists():
        score(np.load(shared,allow_pickle=False))
    s=md.local(s,fit())
    origin=unit(np.array([np.vdot(md.encode(v),s) for v in np.eye(8)]))
    align=np.vdot(md.vals(),origin)
    origin*=align.conjugate()/abs(align)
    qs=Chart([0])
    weights=np.full(35,1/35)
    # Resolve duplicate tangent gradients from the actual projected checkpoint.
    y=qs.ph*origin[qs.ind]; t=(y@origin.conj()).real
    gg=4*np.add.reduceat(t[:,None]*y,qs.ptr,axis=0)
    gg-=np.outer((gg@origin.conj()).real,origin)
    clusters=[]
    for i,g in enumerate(gg):
        c=next((v for v in clusters if np.linalg.norm(gg[v[0]]-g)<1e-5),None)
        if c is None: clusters.append([i])
        else: c.append(i)
    A=np.vstack([real(gg[[v[0] for v in clusters]]).T,np.ones(len(clusters))])
    mass=np.linalg.lstsq(A,np.r_[np.zeros(16),1],rcond=1e-7)[0]
    for v,m in zip(clusters,mass): weights[v]=m/len(v)
    assert weights.min()>0 and abs(sum(weights)-1)<1e-7
    weights/=sum(weights)
    log("origin",projection_leakage=float(np.linalg.norm(s-md.encode(origin)*align/abs(align))),
        gradient=float(np.linalg.norm(weights@gg)),weights=weights.tolist())
    # Complete nonzero-syndrome analytic blocks. LSE covariance lives only in syndrome zero.
    E,B=cv.setup(); H=np.zeros((8192,16,16))
    for c,w in zip(md.CUTS,weights): H+=w*cv.block(c,E,B,cv.SYM)
    lam,U=np.linalg.eigh(H[1:])
    _,_,_,h0,_=qs.data(origin,beta)
    rows,cols=np.where(lam>1e-6)
    order=np.lexsort((rng.random(len(rows)),np.round(lam[rows,cols],9)))
    modes=[]
    for k in order[:30]:
        i,j=int(rows[k]),int(cols[k])
        modes.append((i+1,cx(U[i,:,j]),float(lam[i,j])))
    log("spectrum",soft_modes=[[i,h] for i,_,h in modes],zero_sector=h0.tolist(),
        nullity=int((abs(lam)<1e-6).sum()),negative_count=int((lam< -1e-6).sum()),
        distinct_low=np.unique(lam[lam>1e-6].round(6))[:20].tolist())
    trial=0
    while time.monotonic()-T<args.seconds:
        pair=(trial%5==4 or trial>=75)
        if pair:
            a,b=rng.choice(len(modes),2,replace=False)
            m,n=modes[a],modes[b]
            if m[0]==n[0]: continue
            syms=[0,m[0],n[0],m[0]^n[0]]
            cs=unit(rng.normal(size=2))
            selected=[(m,cs[0]),(n,cs[1])]
        else:
            j=trial-trial//5
            m=modes[j//2]; syms=[0,m[0]]; selected=[(m,(-1.)**(j%2))]
        C=Chart(syms)
        x=np.zeros(C.n,complex); x[:8]=origin
        d=np.zeros_like(x)
        for (h,v,_),k in selected:
            j=C.syms.index(h); d[8*j:8*j+8]+=k*v
        if trial==0:
            test=unit(x+.13*d)
            _,g,q=C.data(test,beta,False)
            err=score(C.lift(test))
            _,_,_,ev,V=C.data(x,beta)
            ray=real(d); estimated=np.sum(ev*(V.T@ray)**2)
            log("crosscheck",engine_max=err,quartic_discrepancy=float(abs(err**2-max(q))),
                ray_curvature=float(estimated),block_curvature=selected[0][0][2])
            assert abs(err**2-max(q))<1e-10 and abs(estimated-selected[0][0][2])<1e-5
        log("launch",trial=trial,components=[[m[0],k] for m,k in selected])
        follow(C,x,unit(d),trial)
        trial+=1
        if audits and (trial%5==0 or trial>74) and time.monotonic()-T<args.seconds:
            refine(*audits.pop(0))
    log("stop",trials=trial,pending_audits=len(audits))


audits=[]
if __name__=="__main__":
    try:
        with threadpool_limits(4):
            run()
    except BudgetReached:
        log("budget_reached",pending_audits=len(audits))
    except Exception:
        import traceback
        log("error",trace=traceback.format_exc())
        raise

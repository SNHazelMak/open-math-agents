"""Foreground H13 pilot. Run from research/ame84 with -B."""
import os
for env in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[env] = "4"
import sys, time, random, json, hashlib, traceback
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
from h13 import TD, ROOT, MODEL, PI, R, local, pairing, sp4, controls, span
import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp
sys.path.insert(0, str(ROOT))
from engine.core import Problem

start = time.monotonic()
clock = lambda: time.monotonic() - start
rng = np.random.default_rng(130814)
rd = random.Random(130814)
P = Problem(8, 4)
D = (4,)*8
C = 2*np.sqrt(3)-3
SMOKE = "--smoke" in sys.argv

def append(name, value):
    if SMOKE: name="smoke_"+name
    with (TD/name).open("a", encoding="utf-8") as f:
        f.write((value if isinstance(value,str) else json.dumps(value))+"\n")

def atomic(name, write):
    if SMOKE: name="smoke_"+name
    tmp = TD/(name+".tmp")
    with tmp.open("wb") as f:
        write(f)
    os.replace(tmp,TD/name)

def unit(v):
    return v/np.linalg.norm(v)

def rr(rows):
    d = {}
    for v in rows:
        for i in sorted(d,reverse=True):
            if v>>i&1: v ^= d[i]
        if v:
            i = v.bit_length()-1
            for j in d:
                if d[j]>>i&1: d[j] ^= v
            d[i] = v
    return tuple(d[i] for i in sorted(d,reverse=True))

def parity(x): return x.bit_count()&1
def kernel(rows,n):
    a=rr(rows)
    piv={x.bit_length()-1 for x in a}
    return [1<<i | sum(((x>>i)&1)<<(x.bit_length()-1) for x in a) for i in range(n) if i not in piv]

def swap(x): return (x>>16) | ((x&65535)<<16)
def perp(S): return kernel(map(swap,S),32)
def dot(u,v): return parity(swap(u)&v)
def sample(rows): return combine(rows,rd.getrandbits(len(rows)))
def combine(rows,b):
    out=0
    while b:
        l=b&-b; out ^= rows[l.bit_length()-1]; b-=l
    return out

CUTS=[tuple(c) for c,_ in P.cuts]
MASKS=[sum(3<<(2*(7-i)) for i in c) for c in CUTS]
MASKS=[m|(m<<16) for m in MASKS]
def good(S):
    return all(len(rr(row & m for row in S))==len(S) and len(rr(row & ~m for row in S))==len(S) for m in MASKS)

def logical(S):
    base=S; q=[]
    for w in perp(S):
        trial=rr((*base,w))
        if len(trial)>len(base): q.append(w);base=trial
    xs=[];zs=[]
    while q:
        x=q.pop()
        z=q.pop(next(i for i,w in enumerate(q) if dot(x,w)))
        xs.append(x);zs.append(z)
        q=[w^(x if dot(w,z) else 0)^(z if dot(w,x) else 0) for w in q]
    return xs,zs

def expand(rows):
    out=[0]
    for w in rows: out += [x^w for x in out]
    return out

def encoded(S):
    xs,zs=logical(S); k=len(xs)
    cuts=[]
    for m in MASKS:
        bits=[1<<i for i in range(32) if m>>i&1]
        rows=[sum(dot(g,b)<<i for i,b in enumerate(bits)) for g in S]
        ns=[combine(bits,w) for w in kernel(rows,16)]
        assert len(ns)==k
        mapped=[sum(dot(n,z)<<i | dot(n,x)<<(k+i) for i,(x,z) in enumerate(zip(xs,zs))) for n in ns]
        assert len(rr(mapped))==k
        cuts.append(sorted(expand(mapped)[1:]))
    return xs,zs,cuts

IDX=np.arange(65536)
PAR=np.array([parity(i) for i in IDX.tolist()],dtype=np.int8)
def pauli(v,w):
    a=w&65535;b=w>>16
    return (1j**((a&b).bit_count()%4))*(1-2*PAR[(IDX^a)&b])*v[IDX^a]

def basis(S,xs,zs):
    v=unit(rng.normal(size=65536)+1j*rng.normal(size=65536))
    for w in (*S,*zs): v=unit(v+pauli(v,w))
    E=[v]
    for x in xs: E += [pauli(b,x) for b in E]
    return np.ascontiguousarray(E).T

def align(S,v):
    # Change stabilizer signs by one physical Pauli; retains every cut purity.
    eq=[]
    for g in S:
        val=np.vdot(v,pauli(v,g)).real
        assert abs(abs(val)-1)<1e-10
        eq.append((swap(g)<<1)|int(val<0))
    a=rr(eq); assert 1 not in a
    return sum((w&1)<<(w.bit_length()-2) for w in a)

class Solver:
    def __init__(self,cuts,k):
        self.n=n=2**k
        self.epigraph_runs=0
        U=self.U=sorted(set().union(*cuts))
        self.ix=np.array([[U.index(w) for w in cut] for cut in cuts])
        a=np.array(U)[:,None]&(n-1);b=np.array(U)[:,None]>>k
        self.perm=a^np.arange(n)
        self.phase=np.array([1j**(((w&(w>>k)&(n-1)).bit_count())%4) for w in U])[:,None]*(1-2*PAR[self.perm&b])
    def calc(self,y):
        v=y[:self.n]+1j*y[self.n:]; scale=np.linalg.norm(v); v/=scale
        pv=self.phase*v[self.perm]
        h=(pv@v.conj()).real
        cut=h[self.ix]; f=(cut*cut).sum(axis=1)
        return f,pv,h,v,scale
    def solve(self,v,refine,deadline):
        y=np.r_[v.real,v.imag]
        best=y.copy(); val=self.calc(y)[0].max()
        phase_end=deadline
        def watch():
            if clock()>phase_end: raise TimeoutError
        def record(y,f):
            nonlocal best,val
            if f.max()<val: best=y.copy();val=f.max()
        def fg(y,beta):
            watch()
            f,pv,h,v,s=self.calc(y); record(y,f)
            w=np.exp(beta*(f-f.max()));w/=w.sum()
            counts=np.bincount(self.ix.ravel(),weights=np.repeat(w,self.ix.shape[1]),minlength=len(h))
            grad=4*((counts*h)@pv-(w@f)*v)/s
            return logsumexp(beta*f)/beta,np.r_[grad.real,grad.imag]
        initial=clock()
        for beta,portion in ([(50,.17),(400,.36),(3000,.55)] if refine else [(400,1)]):
            phase_end=initial+(deadline-initial)*portion
            try:
                y=minimize(fg,y,args=(beta,),jac=True,method="L-BFGS-B",options=dict(maxiter=120 if refine else 48,ftol=1e-13)).x
            except TimeoutError:
                y=best.copy()
        try:
            phase_end=deadline
            if refine:
                @lru_cache(maxsize=1)
                def con(key):
                    watch()
                    u=np.frombuffer(key); f,pv,h,v,s=self.calc(u[:-1]);record(u[:-1],f)
                    grad=4*((h[:,None]*pv)[self.ix].sum(axis=1)-f[:,None]*v)/s
                    return u[-1]-f,np.c_[-grad.real,-grad.imag,np.ones(len(f))]
                u=np.r_[best,val]
                self.epigraph_runs+=1
                minimize(lambda u:(u[-1],np.r_[np.zeros(len(u)-1),1.]),u,jac=True,method="SLSQP",
                         constraints=[dict(type="ineq",fun=lambda u:con(u.tobytes())[0],jac=lambda u:con(u.tobytes())[1]),
                                      dict(type="eq",fun=lambda u:u[:-1]@u[:-1]-1,jac=lambda u:np.r_[2*u[:-1],0])],
                         options=dict(maxiter=120,ftol=1e-13))
        except TimeoutError: pass
        return float(np.sqrt(val)),unit(best[:self.n]+1j*best[self.n:])

def seed(k,i):
    n=2**k
    if i%3==0: return unit(rng.normal(size=n)+1j*rng.normal(size=n))
    if k==3 and i%3==2:
        t=rd.uniform(-1,2)
        return unit(np.array([1,1,1j,1j,-1j,1,-1,1j])+t*np.array([0,1+1j,0,1+1j,-1-1j,0,-1-1j,0]))
    v=np.exp(1j*np.pi/4*np.array([j.bit_count() for j in range(n)]))/np.sqrt(n)
    ix=np.arange(n)
    for _ in range(8*k):
        j,l=rd.sample(range(k),2); bit=1<<j
        op=rd.randrange(3)
        if op==0: v=(np.where(ix&bit,-1,1)*v+v[ix^bit])/np.sqrt(2)
        if op==1: v=v*np.where(ix&bit,1j,1)
        if op==2: v=v[ix^(((ix>>l)&1)<<j)]
    return v

ID=tuple(range(8)); I=tuple(range(16))
def comp(a,b): return tuple(a[j] for j in b)
def inv(a): return tuple(a.index(j) for j in range(len(a)))
def closure(gs):
    out=[ID];seen={ID}
    for p in out:
        for g in gs:
            q=comp(g,p)
            if q not in seen:out.append(q);seen.add(q)
    return out

def order(p):
    q=tuple(range(len(p)));t=q
    for i in range(1,100):
        q=comp(p,q)
        if q==t:return i
    raise ValueError

def liftclose(gs,actions):
    identity=(I,)*8
    out=[ID];lut={ID:identity}
    for p in out:
        for g,t in zip(gs,actions):
            q=comp(g,p);m=tuple(comp(t[p[i]],lut[p][i]) for i in ID)
            if q in lut:
                if m!=lut[q]:return None
            else:lut[q]=m;out.append(q)
    return lut

def table(cols):return tuple(expand(cols))

def uniform_reps(gs,tables,mult,inv_idx):
    # Evaluate the finite Cayley graph presentation simultaneously on all admissible
    # generator images. Quotient the surviving tuples by simultaneous conjugation.
    e=tables.index(I)
    options=[[i for i,t in enumerate(tables) if order(g)%order(t)==0] for g in gs]
    choices=np.stack(np.meshgrid(*options,indexing="ij"),axis=-1).reshape(-1,len(gs))
    vertices={ID:np.full(len(choices),e,dtype=np.int16)};queue=[ID]
    ok=np.ones(len(choices),bool)
    for p in queue:
        for j,g in enumerate(gs):
            q=comp(g,p); ids=mult[choices[:,j],vertices[p]]
            if q in vertices:ok &= ids==vertices[q]
            else:vertices[q]=ids;queue.append(q)
    remaining=set(map(tuple,choices[ok].tolist()));classes=[]
    while remaining:
        row=min(remaining)
        orbit=np.stack([mult[mult[:,a],inv_idx] for a in row],axis=1)
        remaining.difference_update(map(tuple,orbit.tolist()))
        image_size=len(closure_local([tables[i] for i in row]))
        if image_size>1:classes.append((image_size,row))
    classes.sort(key=lambda t:(-t[0],t[1]))
    return classes

def closure_local(gs):
    seen={I};q=[I]
    for a in q:
        for b in gs:
            c=comp(a,b)
            if c not in seen:seen.add(c);q.append(c)
    return seen

def induced_gl(gs,gl):
    # Induce the faithful action of the order-six point stabilizer on its three
    # involutions. GL(2,2) permutes its three nonzero X labels, acting dually on Z.
    reps=[next(p for p in gl if p[0]==i) for i in ID]
    invol=[p for p in gl if p[0]==0 and order(p)==2]
    assert len(invol)==3
    def label(h):
        x=[0]+[1+invol.index(comp(comp(h,b),inv(h))) for b in invol]
        z=[next(i for i in range(4) if all(parity(i&x[j])==parity(a&j) for j in (1,2))) for a in range(4)]
        return tuple(x[b&3]|z[b>>2]<<2 for b in I)
    return [[label(comp(inv(reps[g[i]]),comp(g,reps[i]))) for i in ID] for g in gs]

def actions():
    lines={frozenset(map(int,s)) for s in "016 034 057 123 145 247 256 367".split()}
    gl=[p for p in permutations(ID) if all(frozenset(p[i] for i in l) in lines for l in lines)]
    assert len(gl)==48
    cycle=next(p for p in gl if order(p)==8)
    quadruples=[p for p in gl if order(p)==4]
    qgens=next((a,b) for a,b in combinations(quadruples,2) if comp(a,a)==comp(b,b) and comp(a,b)!=comp(b,a)
               and len(closure([a,b]))==8 and len({p[0] for p in closure([a,b])})==8)
    extra=next(p for p in gl if len(closure([cycle,p]))==48)
    tables=[tuple(t) for t in sp4()]
    lookup={t:i for i,t in enumerate(tables)}
    mult=np.array([[lookup[comp(a,b)] for b in tables] for a in tables],dtype=np.int16)
    inv_idx=np.array([lookup[inv(t)] for t in tables])
    frames=rd.sample(tables,8)
    for name,gs in [('D8',(PI,R)),('Q8',qgens),('Z8',(cycle,)),('GL23',(cycle,extra))]:
        gs=tuple(gs)
        def emit(label,acts):
            lut=liftclose(gs,acts)
            assert lut is not None and len(lut)=={'D8':8,'Q8':8,'Z8':8,'GL23':48}[name]
            return name,label,gs,acts
        yield emit("trivial",[(I,)*8 for g in gs])
        if name=="D8":
            ref=tuple(table((8,4,2,1) if i%2==0 else (10,4,2,5)) for i in ID)
            yield emit("record",[(I,)*8,ref])
        classes=uniform_reps(gs,tables,mult,inv_idx)
        take=classes[:(1 if name=="D8" else 2)]
        append("actions.jsonl",dict(group=name,generators=gs,hom_conjugacy_classes=1+len(classes),selected=take))
        for size,row in take:
            acts=[(tables[a],)*8 for a in row]
            yield emit("uniform-"+"-".join(map(str,row)),acts)
        # A nonconstant coboundary; a valid but locally frame-equivalent sampling control.
        if name=="GL23":
            yield emit("induced-S3",induced_gl(gs,gl))
        else:
            yield emit("site-frame",[[comp(frames[g[i]],inv(frames[i])) for i in ID] for g in gs])

def transform(p,t):
    lut=[[((t[i][j]&3)|((t[i][j]>>2)<<16))<<(2*(7-p[i])) for j in range(16)] for i in ID]
    def run(x):
        return sum(row[local(x,i)] for i,row in enumerate(lut))
    return run

def orbit_extend(S,v,ops):
    cur=rr((*S,v))
    while True:
        if any(dot(x,y) for x,y in combinations(cur,2)):return ()
        new=rr((*cur,*(op(w) for w in cur for op in ops)))
        if new==cur:return cur
        cur=new

def subcode(S,ops,target):
    while len(S)>target:
        diffs=rr(op(x)^x for x in S for op in ops)
        tests=[sum(parity(b&g)<<i for i,g in enumerate(S)) for b in kernel(diffs,32)]
        t=sample(rr(tests))
        if not t:return ()
        S=rr(combine(S,x) for x in kernel([t],len(S)))
    return S

class Generator:
    def __init__(self,ops,target):
        self.ops=ops;self.target=target;self.S=();self.reject=0
        self.trans=[tuple(op(1<<j) for j in range(32)) for op in ops]
    def step(self):
        if self.reject>=200:self.reject=0;self.S=()
        S=self.S;op=self.ops
        if not self.reject:
            self.pools=[perp(S)]
            orth=kernel(S,32)
            for T in self.trans:
                eq=[sum(parity(((1<<j)^w)&b)<<j for j,w in enumerate(T)) for b in orth]
                self.pools.append(kernel([*map(swap,S),*eq],32))
            # Add vectors fixed modulo S by all generators (one-dimensional extension).
            eq=[sum(parity(((1<<j)^w)&b)<<j for j,w in enumerate(T)) for T in self.trans for b in orth]
            self.pools.append(kernel([*map(swap,S),*eq],32))
        self.reject+=1
        v=sample(rd.choice(self.pools))
        if len(rr((*S,v)))==len(S):return ()
        O=orbit_extend(S,v,op)
        if not O or len(O)>self.target or not good(O):return ()
        self.S=O;self.reject=0
        if len(O)==self.target:self.S=();return O
        return ()

def profile(S,cuts,k):
    sets=list(map(set,cuts))
    comm=sorted(len(rr(sum(pairing(x,y,k)<<i for i,y in enumerate(rr(c))) for x in rr(c))) for c in cuts)
    wt=Counter(sum(bool(local(x,i)) for i in ID) for x in expand(S))
    inter=Counter(len(a&b)+1 for a,b in combinations(sets,2))
    u=len(set.union(*sets))
    data=(u,comm,sorted(wt.items()),sorted(inter.items()))
    return hashlib.sha256(repr(data).encode()).hexdigest()[:20],u,comm,dict(wt),dict(inter)

def full(v):return P.metrics(unit(v).reshape(D))["max_err"]
def codecheck(v,score,S,xs,zs,phi):
    global best_state,best_score
    if score>=best_score:return
    state=unit(v).reshape(D)
    actual=full(state)
    assert abs(actual-score)<1e-10,(actual,score)
    if actual<best_score:
        best_state=state;best_score=actual
        savebest()
        atomic("best_code.npz",lambda f:np.savez(f,S=S,X=xs,Z=zs,phi=phi))
        append("HIT.md",f"Verified (re-scored): {actual:.17g} at {clock():.2f}s; material={actual<C-1e-6}; AME candidate={actual**2<1e-12}.")

def savebest():
    atomic("best_state.npy",lambda f:np.save(f,best_state))

def control():
    assert not controls()
    # Use model's exact chart, never its frame reconstruction or any external state.
    sys.path.insert(0,str(MODEL.parent))
    import model
    for env in ("OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS"):os.environ[env]="4"
    S=rr(a|(b<<16) for a,b,_ in model.GENS)
    assert len(S)==13 and good(S) and not good((*S,0x55))
    gs=(PI,R);ref=tuple(table((8,4,2,1) if i%2==0 else (10,4,2,5)) for i in ID)
    lifted=liftclose(gs,[(I,)*8,ref])
    assert lifted is not None and len(lifted)==8 and all(rr(transform(g,t)(w) for w in S)==S for g,t in lifted.items())
    xs,zs,cuts=encoded(S); sol=Solver(cuts,3);E=basis(S,xs,zs)
    v=unit(model.encode(model.vals())); w=align(S,v)
    def logical_v(v):
        v=pauli(unit(v),w); phi=E.conj().T@v
        assert np.linalg.norm(E@phi-v)<1e-10
        return unit(phi)
    phi=logical_v(v)
    def fs(phi):return sol.calc(np.r_[phi.real,phi.imag])[0]
    line=logical_v(model.encode(model.V0))
    split=Counter(fs(line).round(10))
    assert sorted(split.values())==[16,19]
    err=fs(phi)**.5
    assert max(abs(err-C))<1e-10 and abs(full(E@phi)-max(err))<1e-10
    # Cross-check each nondegenerate line cut through the requested metrics API.
    for vec in (line,phi):
        state=unit(E@vec).reshape(D)
        for cut,f in zip(P.cuts,fs(vec)):
            one=Problem(8,4);one.cuts=[cut]
            assert abs(one.metrics(state)["max_err"]**2-f)<1e-10
    score,out=sol.solve(phi,True,clock()+20)
    if score<C-1e-8:codecheck(E@out,score,S,xs,zs,out)
    else:assert abs(score-C)<1e-8
    append("controls.jsonl",dict(split=dict(split),encoded=max(err),full=full(E@phi),optimized=score,verified_d8=8))
    return S,v

def run():
    global best_score,best_state
    best_score=np.inf
    paths=[ROOT/"evo"/"best_state.npy",TD.parent/"shared_best.npy"]
    for path in paths:
        if path.exists():
            v=unit(np.load(path,allow_pickle=False).reshape(D));s=full(v)
            if s<best_score:best_score=s;best_state=v;savebest()
    S0,record=control()
    configs=list(actions())
    cores={}
    for g,l,gs,act in configs:
        if g=='D8':
            annih=[]
            for p,t in liftclose(gs,act).items():
                annih.extend(kernel([transform(p,t)(w) for w in S0],32))
            cores[l]=rr(kernel(annih,32))
            assert all(rr(transform(p,t)(w) for w in cores[l])==cores[l] for p,t in zip(gs,act))
            append('actions.jsonl',dict(group=g,lift=l,record_invariant_core_dimension=len(cores[l])))
    cells=[(g,l,k,'orbit') for g,l,_,_ in configs for k in (3,4,5)]
    cells.extend(('D8',l,5,'sub') for l,v in cores.items() if len(v)>=11)
    cells.sort(key=lambda c:(c[-1]!='sub',c[2],c[1],c[0]))
    stats={c:[] for c in cells}; last=0
    def summary(final=False):
        nonlocal last
        last=clock()
        lines=['# H13 symmetric encoded codes (finite sample, not a theorem)', '',
               '|Group / lift / k / source|Codes|Best|Median|Min union|Best hash|','|---|---:|---:|---:|---:|---|']
        for c,rows in stats.items():
            if rows:
                b=min(rows);line=f'{len(rows)}|{b[0]:.10g}|{np.median([r[0] for r in rows]):.8g}|{min(r[1] for r in rows)}|{b[2]}'
            else:line='0|—|—|—|—'
            lines.append(f"|{' / '.join(map(str,c))}|{line}|")
        for k in sorted({c[2] for c in stats}):
            vals=[r[1] for c,rows in stats.items() if c[2]==k for r in rows]
            lines.append(f'\nMinimum sampled union at k={k}: {min(vals) if vals else "not sampled"}.')
        if final:
            # Disk readback is verification only, never a search seed.
            saved=np.load(TD/(("smoke_" if SMOKE else "")+"best_state.npy"),allow_pickle=False)
            assert saved.shape==D and abs(np.linalg.norm(saved)-1)<1e-12
            actual=full(saved)
            assert abs(actual-best_score)<1e-10
            lines.extend(['','## Conclusion',f'Verified (re-scored) best full-state error: {actual:.17g}.',
                          f'Material improvement: {best_score<C-1e-6}.',f'AME candidate: {best_score**2<1e-12}.',
                          f'Distinct screened cell entries: {sum(map(len,stats.values()))}.',f'Cells with data: {sum(bool(v) for v in stats.values())}/{len(stats)}.',
                          'Zero rows mean no screened code, not infeasibility.','Invariant hashes are heuristic, not equivalence certificates.',
                          'Logical search values are upper bounds.','Site-frame coboundaries are sampling controls, not inequivalent code families.',
                          'Scope: finite sample only.'])
        atomic("summary.md",lambda f:f.write(('\n'.join(lines)+'\n').encode()))
        if final and best_score>=C-1e-6:atomic("dead_ends.md",lambda f:f.write(('\n'.join(lines)+'\n').encode()))
    summary()
    end=42*60
    def cellwork(c,finish):
        g,l,k,src=c
        _,_,gs,act=next(x for x in configs if x[:2]==(g,l))
        ops=[transform(p,t) for p,t in zip(gs,act)]
        gen=Generator(ops,16-k)
        seen=set(); batch=[]; begin=clock(); proposals=0; feasible=0
        def evaluate(S,sol,xs,zs,phi,score):
            if score<best_score:
                E=basis(S,xs,zs)
                codecheck(E@phi,score,S,xs,zs,phi)
        while clock()<begin+0.56*(finish-begin) and len(batch)<150:
            proposals+=1
            S=subcode(cores[l],ops,16-k) if src=='sub' else gen.step()
            if not S or S==S0 or (k==3 and len(rr((*S0,*S)))<=14) or (k==4 and len(rr((*S0,*S)))==13):continue
            feasible+=1
            xs,zs,cuts=encoded(S);h,u,comm,wt,inter=profile(S,cuts,k)
            if h in seen:continue
            seen.add(h)
            sol=Solver(cuts,k)
            seeds=[seed(k,i) for i in range(3)]
            if src=='sub':
                E=basis(S,xs,zs);phi=E.conj().T@pauli(record,align(S,record))
                assert abs(np.linalg.norm(phi)-1)<1e-9
                seeds[2]=unit(phi)
            result=None
            for v in seeds:
                hit=sol.solve(v,False,finish)
                if result is None or hit[0]<result[0]:result=hit
                if hit[0]<best_score:evaluate(S,sol,xs,zs,hit[1],hit[0])
            s,phi=result
            row=dict(cell=c,hash=h,rref=list(map(hex,S)),union=u,comm=comm,site_weights=wt,intersections=inter,
                     screen=s,refined=None,starts=0)
            batch.append([s,S,xs,zs,cuts,phi,row])
        keep=sorted(batch,key=lambda x:x[0])[:int(np.ceil(len(batch)*.15))]
        for pos,item in enumerate(keep):
            s,S,xs,zs,cuts,phi,row=item
            if clock()>=finish:break
            sol=Solver(cuts,k)
            allot=clock()+(finish-clock())/(len(keep)-pos)
            for i in range(20):
                if clock()>=finish:break
                until=clock()+max(0,allot-clock())/(20-i)
                hit=sol.solve(phi if not i else seed(k,i-1),True,until)
                if hit[0]<s:
                    s,phi=hit;evaluate(S,sol,xs,zs,phi,s)
                row['starts']+=1
            item[0]=s;item[5]=phi;row['refined']=s
            row['epigraph_runs']=sol.epigraph_runs
        for s,S,xs,zs,cuts,phi,row in batch:
            row['elapsed']=clock()
            append('progress.jsonl',row)
            if s<.55:append('codes_good.jsonl',dict(row,phi=np.stack([phi.real,phi.imag],axis=1).tolist()))
            stats[c].append((s,row['union'],row['hash']))
        append('cells.jsonl',dict(cell=c,proposals=proposals,feasible=feasible,distinct=len(batch),elapsed=clock()))
        if clock()-last>=250:summary()
    if SMOKE:
        cellwork(cells[0],clock()+3)
        assert stats[cells[0]]
        summary(True)
        return
    for i,c in enumerate(cells):
        now=clock()
        if now>=end:break
        cellwork(c,now+(min(38*60,end)-now)/(len(cells)-i))
    if clock()<end-40:
        extra=[(g,l,6,'orbit') for g,l,_,_ in configs]+[('D8',l,6,'sub') for l,v in cores.items() if len(v)>=10]
        for i,c in enumerate(reversed(extra)):
            stats[c]=[]
            cellwork(c,clock()+(end-clock())/(len(extra)-i))
    summary(True)
    append("notebook.md",f"\n**Verified (re-scored):** final best {full(best_state):.17g}. **Numerical:** finite-sample cell counts and endpoints are in summary.md. Reproduce with the manifest command above.")

if __name__=="__main__":
    try: run()
    except Exception:
        append("errors.log",traceback.format_exc());raise SystemExit(1)

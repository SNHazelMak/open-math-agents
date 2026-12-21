import os
for env in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[env] = "4"
import sys
import time
import json
import hashlib
import itertools as it
from pathlib import Path
from collections import Counter, defaultdict
import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp

HOME = Path(__file__).resolve().parent
sys.path.insert(0, str(HOME.parents[2]))
from engine.core import Problem

P = Problem(8, 4)
start = time.monotonic()
rng = np.random.default_rng(34)
mul = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], np.uint16)
v = np.arange(65536, dtype=np.uint32)
digits = ((v[:, None] >> (2*np.arange(8))) & 3).astype(np.uint16)
weights = (1 << (2*np.arange(8))).astype(np.uint32)
tr = np.array([0,0,1,1], np.uint8)
pairs = list(it.combinations(range(8),2))
tri = list(it.combinations(range(8),3))
four = [tuple(s) for s,_ in P.cuts]
Q = [0,274,38439,64932]
C = 2*np.sqrt(3)-3
B = np.array([list(x) for x in ('0023','0001','2003','3130')], np.uint16)
X = np.array([list(x) for x in ('3231','2332','3332','1222')], np.uint16)
base = np.block([[B,X],[X,B]])
mut = base.copy()
mut[1,5] ^= 1
mut[5,1] ^= 1
smoke = "--smoke" in sys.argv
counts = Counter()
hist = defaultdict(Counter)
bestclass = {}
top = []
cube_top = []
best = float("inf")
controls = {}
checkpoint_at = 0.
id_offset = 0


def elapsed():
    return time.monotonic()-start


def dump(name, data):
    dest = HOME/name
    tmp = dest.with_suffix(dest.suffix+".part")
    tmp.write_text(json.dumps(data, indent=1), encoding="utf8")
    os.replace(tmp,dest)


def log(name,data):
    with (HOME/name).open("a",encoding="utf8") as f:
        print(json.dumps(data),file=f)


def save(name,state):
    tmp = HOME/(name+".part")
    with tmp.open("wb") as f:
        np.save(f,state)
    os.replace(tmp,HOME/name)
    return hashlib.sha256((HOME/name).read_bytes()).hexdigest()


def masks():
    idx = {t:1<<i for i,t in enumerate(tri)}
    faces = [t for t in tri if any(len({(x>>j)&1 for x in t})==1 for j in range(3))]
    mk = [tuple(map(int,s)) for s in ("057","123","145","367","016","034","247","256")]
    def orbit(ts):
        return {sum(idx[tuple(sorted(p[i] for i in t))] for t in ts)
                for p in it.permutations(range(8))}
    return np.array(sorted(orbit(faces)),np.uint64), orbit(mk)


cube, mk = masks()


def dotbit(a,b):
    # Tr(1*1)=0, Tr(w*w)=Tr(w)=1.
    z = ((a << 1) & 0xaaaa) ^ ((a >> 1) & 0x5555) ^ (a & 0xaaaa)
    return np.bitwise_count(z & b) % 2


def axmap(A):
    return np.bitwise_xor.reduce([mul[A[i],digits[:,i,None]] @ weights for i in range(8)])


def state(A,q,c):
    quad = np.zeros(len(v),np.uint8)
    for i,j in pairs:
        quad ^= tr[mul[A[i,j],mul[digits[:,i],digits[:,j]]]]
    amp = sum(a*(1.-2*dotbit(int(b),v)) for a,b in zip(c,q))
    return ((1.-2*quad)*amp/256).reshape((4,)*8).transpose().copy()


def packed(s):
    return int(sum(3*int(weights[i]) for i in s))


def synd(A):
    ax = axmap(A)
    def span(s):
        m = packed(s)
        xs = v[(v & m)==v]
        return (ax[xs,None]^xs).ravel()
    okay = np.ones(65536,bool)
    for s in pairs:
        okay[span(s)] = False
    touched = np.zeros(65536,np.uint64)
    for i,t in enumerate(tri):
        touched[span(t)] |= np.uint64(1<<i)
    return ax, okay, touched


def table(ax,s):
    m = packed(s)
    xs = v[(v&m)==v]
    key = ax[xs] & (65535^m)
    order = np.argsort(key,kind="stable")
    return key[order],xs[order],65535^m


def tables(ax):
    return [(table(ax,s),table(ax,t)) for s,t in P.cuts]


def sector(tabs,okay):
    for sides in tabs:
        for key,x,m in sides:
            if len(np.unique(key))<256:
                # Equal syndrome sectors iff a Pauli on the corresponding side links them.
                okay &= ~np.isin(v&m,np.unique(key))
    return okay


def diffs(q):
    return np.array([int(a)^int(b) for a,b in it.combinations(q,2)],int)


def classify(t):
    return "cube" if np.any((cube & t)==t) else "MK" if int(t) in mk else "other"


def tensor(tabs,q):
    # Each row represents one Pauli, up to a single overall unit-modulus factor.
    # Return cut Gram matrices of the 16 ordered coefficient products.
    q = np.array(q,np.uint32)
    delta = (q[:,None]^q).ravel()
    G = np.zeros((35,16,16),np.int16)
    for i,((key,x,m),_) in enumerate(tabs):
        for d in np.unique(delta):
            xs = x[np.searchsorted(key,d&m):np.searchsorted(key,d&m,side="right")]
            if d==0:
                xs = xs[xs!=0]
            ix = np.flatnonzero(delta==d)
            signs = 1-2*dotbit(q[ix%4],xs[:,None]).astype(np.int16)
            G[i][np.ix_(ix,ix)] = signs.T @ signs
    return G


def errors(G,c):
    z = (np.conj(c[:,None])*c).ravel()
    return np.sqrt(np.maximum(0,(np.conj(z) * (G @ z)).sum(1).real))


def fp(psi):
    found = []
    for t in tri:
        a = psi.transpose(t+tuple(j for j in range(8) if j not in t)).reshape(64,-1)
        if np.linalg.norm(64*(a@a.conj().T)-np.eye(64))**2/64>1e-8:
            found.append("".join(map(str,t)))
    return found


def control():
    for A,targets in [(base,[15]),(mut,[3]*4)]:
        psi = state(A,[0],[1])
        official = P.metrics(psi)["max_err"]
        err = P.cut_errors(psi)
        assert np.allclose(sorted(err**2),[0]*(35-len(targets))+targets,atol=1e-12)
        assert abs(official-np.sqrt(max(targets)))<1e-12 and not fp(psi)
        bad = [four[i] for i in np.flatnonzero(err>1e-8)]
        if A is base:
            assert bad==[(0,2,5,7)]
        controls["base" if A is base else "mutant"] = {"bad":bad,"max":official,"triple_defects":[]}
    ax,ok,t = synd(mut)
    tabs = tables(ax)
    valid = sector(tabs,ok.copy())
    def check(q):
        ds = diffs(q)
        return np.all(valid[ds]) and classify(np.bitwise_or.reduce(t[ds]))=="cube"
    global Q
    for rev,swap,scale in it.product(range(2),range(2),(1,2,3)):
        d = digits[Q].copy()
        if rev: d = d[:,::-1]
        if swap: d = ((d&1)<<1)|(d>>1)
        q = (mul[scale,d]@weights).tolist()
        if check(q):
            Q = q
            controls["convention"] = [rev,swap,scale]
            break
    else:
        raise AssertionError("no convention passed")
    touch = np.bitwise_or.reduce(t[diffs(Q)])
    controls.update(labels=Q,cube_count=int(sum((cube&touch)==touch)),cube_orbit=len(cube),
                    sector_valid=True,touched=[tri[i] for i in range(56) if int(touch)>>i&1])
    assert len(cube)==840
    gram=tensor(tabs,Q)
    indices=[4*i+j for i,j in it.combinations(range(4),2)]
    reversed_indices=[4*j+i for i,j in it.combinations(range(4),2)]
    sa,sb=gram[:2,indices,reversed_indices]
    assert np.all(sa==-sb) and np.all(abs(sa)==1)
    controls["opposite_pair_signs"]={"cuts":four[:2],"signs":sa.tolist(),
                                      "squared_error_lower_bound":"3/5"}
    residual = []
    for i in range(5):
        q = rng.choice(65536,4,replace=False)
        if i==4: q[-1]=q[0]^q[1]^q[2]
        c = rng.normal(size=4)+1j*rng.normal(size=4)
        c /= np.linalg.norm(c)
        psi = state(mut,q,c)
        alt = errors(tensor(tabs,q),c)
        residual.append(max(abs(P.metrics(psi)["max_err"]-max(alt)),
                            np.max(abs(P.cut_errors(psi)-alt))))
    assert max(residual)<1e-12, residual
    controls["residuals"] = residual
    dump("controls.json",controls)


def graphkey(A):
    return "".join(str(int(A[i,j])) for i,j in pairs)


def graph(k):
    A = np.zeros_like(base)
    for (i,j),val in zip(pairs,k):
        A[i,j]=A[j,i]=int(val)
    return A


def ranks(batch,subsets):
    s = np.array(subsets)
    other = np.array([[j for j in range(8) if j not in t] for t in subsets])
    a = batch[:,s[:,:,None],other[:,None,:]].copy().reshape(-1,s.shape[1],other.shape[1])
    # GF(4) Gaussian elimination; binary rank is twice this rank.
    n,r,k = a.shape
    rank = np.zeros(n,int)
    for j in range(k):
        present = (np.arange(r)>=rank[:,None]) & (a[:,:,j]!=0)
        ix = np.flatnonzero(present.any(1))
        p = present.argmax(1)[ix]
        u = rank[ix]
        a[ix,u],a[ix,p] = a[ix,p].copy(),a[ix,u].copy()
        pivot = mul[np.array([0,1,3,2])[a[ix,u,j]][:,None],a[ix,u]]
        factors = a[ix,:,j].copy()
        factors[np.arange(len(ix)),u]=0
        a[ix] ^= mul[factors[:,:,None],pivot[:,None,:]]
        rank[ix]+=1
    return rank.reshape(len(batch),len(subsets))


def generate(limit=None):
    def mods():
        for n in (1,2):
            for edges in it.combinations(range(28),n):
                for vals in it.product((1,2,3),repeat=n):
                    yield edges,vals
        seen = set()
        for n in (3,4):
            for _ in range(10000):
                while True:
                    edges = tuple(sorted(rng.choice(28,n,replace=False).tolist()))
                    vals = tuple(rng.integers(1,4,n).tolist())
                    if (edges,vals) not in seen: break
                seen.add((edges,vals))
                yield edges,vals
    viable = []
    stream = mods()
    if limit is not None: stream=it.islice(stream,limit)
    until = elapsed()+360
    while elapsed()<until:
        batch = list(it.islice(stream,64))
        if not batch: break
        arr = np.repeat(base[None,:,:],len(batch),axis=0)
        for A,(edges,vals) in zip(arr,batch):
            counts[f"generated_{len(edges)}"]+=1
            for e,val in zip(edges,vals):
                i,j=pairs[e]
                A[i,j]^=val
                A[j,i]^=val
        arr = arr[(ranks(arr,tri)==3).all(1)]
        counts["3_uniform"]+=len(arr)
        if len(arr):
            rs = ranks(arr,four)
            for A,r in zip(arr,rs):
                if r.min()<3: continue
                nd = int(sum(r==3))
                counts["all_ranks_ge64"]+=1
                counts[f"deficient_{nd}"]+=1
                if not nd:
                    psi=state(A,[0],[1])
                    record(psi,"flat_graph",dict(graph=graphkey(A)),np.zeros(35))
                else: viable.append((nd,graphkey(A)))
        checkpoint()
    rng.shuffle(viable)
    return [(4,graphkey(mut))]+[p for p in viable if p[1]!=graphkey(mut)]


def checkpoint(force=False):
    global checkpoint_at
    if not force and elapsed()-checkpoint_at<60: return
    checkpoint_at = elapsed()
    dump("checkpoint.json",{"wall":elapsed(),"counts":dict(counts),"in_family_histograms":dict(hist),
                            "best_per_class":bestclass,"controls":controls})
    if top:
        tmp = HOME/"quartets.jsonl.part"
        tmp.write_text("".join(json.dumps(item)+"\n" for _,item in top),encoding="utf8")
        os.replace(tmp,HOME/"quartets.jsonl")


def census(viable,duration):
    until=elapsed()+duration
    # Store diverse representatives per graph and class, not the full sampled census.
    pool=defaultdict(list)
    for nd,k in viable:
        if elapsed()>=until: break
        A=graph(k)
        ax,okay,touch=synd(A)
        valid=sector(tables(ax),okay.copy())
        ids=np.flatnonzero(valid)
        counts["mutants_screened"]+=1
        if len(ids)<3: continue
        seen=set()
        def batch(rows):
            rows=np.unique(np.sort(rows,axis=1),axis=0)
            a,b,c=rows.T
            ds=np.stack([a,b,c,a^b,a^c,b^c],1)
            keep=okay[ds].all(1)
            for row,di in zip(rows[keep],ds[keep]):
                key=tuple(map(int,row))
                if key in seen: continue
                seen.add(key)
                counts["quartets"]+=1
                aff=key[0]^key[1]==key[2]
                counts["non_affine"]+=int(not aff)
                if not np.all(valid[di]): continue
                kind=classify(np.bitwise_or.reduce(touch[di]))
                counts["sector_valid"]+=1
                counts["class_"+kind]+=1
                tally[kind]+=1
                if tally[kind]<=12 or rng.random()<12/tally[kind]:
                    rep=(k,(0,)+key,kind)
                    if len(sample[kind])<12: sample[kind].append(rep)
                    else: sample[kind][rng.integers(12)]=rep
        tally=Counter()
        sample=defaultdict(list)
        if k==graphkey(mut): batch(np.array([Q[1:]]))
        # Importance-sample full sector-valid labels; explicitly include affine cliques
        # and domains restricted to a randomly chosen cube embedding.
        for j in range(6):
            domain=ids
            if j>=2:
                mask=cube[rng.integers(len(cube))]
                domain=ids[(touch[ids]&mask)==touch[ids]]
            if len(domain)<3: continue
            rows=rng.choice(domain,(1024,3))
            rows[:256,2]=rows[:256,0]^rows[:256,1]
            batch(rows)
        if tally:
            counts["with_quartets"]+=1
            for cl in tally: pool[cl].extend(sample[cl])
        checkpoint()
    for cl in pool: rng.shuffle(pool[cl])
    return pool


eye4=np.eye(4,dtype=int)
exps=(eye4[None,:,:]-eye4[:,None,:]).reshape(16,4)
freq=exps[:,None]-exps[None,:]
gridix=np.indices((64,64,64),dtype=np.int16).reshape(3,-1).T
halfgrid=np.indices((32,32,32),dtype=np.int16).reshape(3,-1).T
lut=np.cos(np.arange(64)*np.pi/32)


def phasegrid(G):
    # Coefficients of real Fourier characters, in exact units of 1/16.
    cols={}
    for i,j in zip(*np.where(np.any(G!=0,axis=0))):
        f=tuple(freq[i,j,1:])
        f=max(f,tuple(-x for x in f))
        cols.setdefault(f,np.zeros(35,np.int32))[:] += G[:,i,j]
    fs=np.array(list(cols),np.int16)
    w=np.unique(np.array(list(cols.values())).T,axis=0)
    # Quarter-turn phases attain cos(2*dtheta)=+/-1 and include a solution
    # whenever a non-affine quartet can cancel every independent pair term.
    ix4=np.indices((4,4,4)).reshape(3,-1).T
    exact=(np.array([1,0,-1,0])[(ix4@fs.T)%4]@w.T).max(1)
    hit=np.flatnonzero(exact==0)
    if len(hit): return ix4[hit[0]]*np.pi/2,True
    # Affine quartets cannot be AME (>=14 surviving stabilizers, reflection H34).
    bestval=float("inf")
    wf=np.ascontiguousarray(w.T,dtype=float)
    points=halfgrid if not np.any(fs%2) else gridix
    for begin in range(0,len(points),8192):
        grid=points[begin:begin+8192]
        values=(lut[(grid@fs.T)%64]@wf).max(1)
        i=values.argmin()
        if values[i]<bestval:
            bestval=values[i]
            angles=grid[i]*np.pi/32
    return angles,False


def polish(G,angles):
    u=np.exp(1j*np.r_[0,angles])/2
    def vals(x):
        c=x[:4]+1j*x[4:8]
        return errors(G,c)**2
    x=np.r_[u.real,u.imag,max(errors(G,u))**2]
    g=G.astype(float)
    def cons(x):
        return x[-1]-vals(x)
    def jac(x):
        c=x[:4]+1j*x[4:8]
        z=np.outer(c.conj(),c)
        y=(g@z.ravel()).reshape(35,4,4)
        h=4*(y.transpose(0,2,1)@c)
        return np.c_[-h.real,-h.imag,np.ones(35)]
    res=minimize(lambda x:x[-1],x,method="SLSQP",
                 jac=lambda x:np.r_[np.zeros(8),1.],
                 constraints=[dict(type="ineq",fun=cons,jac=jac),
                              dict(type="eq",fun=lambda x:x[:8]@x[:8]-1,
                                   jac=lambda x:np.r_[2*x[:8],0.])],
                 options=dict(maxiter=120,ftol=1e-12))
    c=res.x[:4]+1j*res.x[4:8]
    if not np.isfinite(c).all() or not np.linalg.norm(c): return u
    c/=np.linalg.norm(c)
    return c if max(errors(G,c))<max(errors(G,u)) else u


def record(psi,cl,params,independent=None):
    global best
    psi=psi/np.linalg.norm(psi)
    score=P.metrics(psi)["max_err"]
    err=P.cut_errors(psi)
    fingerprint=fp(psi)
    item=dict(id=id_offset+counts["evaluated"],family=cl,start_type=params.get("start_type","graph quartet"),
              max_err=score,largest=sorted(err,reverse=True)[:5],fingerprint=fingerprint,
              wall=elapsed(),**{k:v for k,v in params.items() if k!="start_type"})
    counts["evaluated"]+=1
    log("progress.jsonl",item)
    if independent is not None:
        assert np.max(abs(err-independent))<1e-7
    meta=dict(item,errors=err.tolist())
    if score<C-1e-6:
        if independent is None or score<1e-7:
            independent=[]
            for cut in P.cuts:
                m=P.flatten(psi,cut)
                independent.append(np.linalg.norm(256*np.linalg.eigvalsh(m@m.conj().T)-1)/16)
        assert abs(max(independent)-score)<1e-9
        name=f"below_incumbent_{item['id']}"
        meta["second_errors"]=list(independent)
        meta["sha256"]=save(name+".npy",psi)
        dump(name+".json",meta)
        with (HOME/"HIT.md").open("a") as f:
            print(name,score,"numerical AME candidate" if score<1e-9 else "improvement",file=f)
    if score<best:
        best=score
        meta["sha256"]=save("best_state.npy",psi)
        dump("best.json",meta)
    if cl not in bestclass or score<bestclass[cl]["max_err"]:
        bestclass[cl]=item
        save("best_"+cl+".npy",psi)
    if cl in ("cube","MK","other"):
        hist[cl][f"{np.floor(score*20)/20:.2f}"]+=1
        for listing,limit in [(top,1000)]+([(cube_top,10)] if cl=="cube" else []):
            listing.append((score,item))
            listing.sort(key=lambda t:t[0])
            del listing[limit:]
    return item


def solve(entry):
    k,q,cl=entry
    A=graph(k)
    G=tensor(tables(axmap(A)),q)
    witness=None
    if len(set(diffs(q)))==6:
        signs={}
        ij=list(it.combinations(range(4),2))
        for i in np.flatnonzero(G[:,0,0]==0):
            s=tuple(int(G[i,4*a+b,4*b+a]) for a,b in ij)
            opposite=tuple(-x for x in s)
            if opposite in signs:
                witness=[four[signs[opposite]],four[i]]
                counts["certified_squared_floor_3_over_5"]+=1
                break
            signs[s]=i
    angles,exact=phasegrid(G)
    c=polish(G,angles) if not exact else np.exp(1j*np.r_[0,angles])/2
    counts["phase_exact"]+=int(exact)
    params=dict(graph=k,labels=list(q),grid_angles=angles.tolist(),phase_exact=exact,
                opposite_cut_certificate=witness,
                coefficients=[[float(z.real),float(z.imag)] for z in c],
                phases=np.angle(c).tolist())
    return record(state(A,q,c),cl,params,errors(G,c))


class Timeout(Exception):
    pass


def release(item,limit):
    c=np.array([complex(*z) for z in item["coefficients"]])
    psi=state(graph(item["graph"]),item["labels"],c)
    raw=psi.ravel().view(float).copy()
    endpoint=raw
    current=float("inf")
    began=elapsed()
    def obj(x):
        nonlocal current,endpoint
        if elapsed()>=limit: raise Timeout()
        norm=np.linalg.norm(x)
        s=x.view(np.complex128).reshape(P.shape)/norm
        es,gr=[],[]
        for cut in P.cuts:
            m=P.flatten(s,cut)
            d=256*(m@m.conj().T)-np.eye(256)
            es.append(np.vdot(d,d).real/256)
            gr.append(P.unflatten(4*(d@m),cut))
        es=np.array(es)
        if max(es)<current:
            current=max(es)
            endpoint=x.copy()
        tau=max(.0004,.02*np.exp(-4*(elapsed()-began)/max(1,limit-began)))
        f=tau*logsumexp(es/tau)
        g=sum(w*a for w,a in zip(np.exp((es-f)/tau),gr))
        g=(g-np.vdot(s,g).real*s)/norm
        return f,np.ascontiguousarray(g).ravel().view(float)
    try:
        minimize(obj,raw,jac=True,method="L-BFGS-B",options=dict(maxiter=300,maxcor=5,ftol=1e-14))
    except Timeout: pass
    e=record(endpoint.view(complex).reshape(P.shape),"release",
             dict(start_type="full-space release",parent=item["id"],graph=item["graph"],
                  labels=item["labels"],coefficients=item["coefficients"]))
    mask=sum(1<<tri.index(tuple(map(int,t))) for t in e["fingerprint"])
    counts["returned_MK"]+=int(abs(e["max_err"]-C)<1e-6 and mask in mk)
    return e


def main():
    global best,id_offset
    if (HOME/"best.json").exists():
        best=json.loads((HOME/"best.json").read_text())["max_err"]
    if (HOME/"progress.jsonl").exists():
        with (HOME/"progress.jsonl").open(encoding="utf8") as f:
            id_offset=sum(1 for _ in f)
    control()
    if smoke:
        assert np.min(ranks(mut[None],tri))==3
        assert sum(ranks(mut[None],four)[0]==3)==4
        generate(9)
        assert counts["generated_1"]==9
        pool=census([(4,graphkey(mut))],2)
        assert pool["cube"]
        item=solve((graphkey(mut),tuple(Q),"cube"))
        release(item,elapsed()+1.8)
        dump("smoke.json",{"controls":controls,"counts":dict(counts),"quartet":item,"wall":elapsed()})
        return
    viable=generate()
    pool=census(viable,min(720,1900-elapsed()))
    end=min(2100,elapsed()+600)
    seen=set()
    queues=[pool[k] for k in ("cube","MK","other")]
    first=(graphkey(mut),tuple(Q),"cube")
    while elapsed()<end and (first or any(queues)):
        batch=[first] if first else [q.pop() for q in queues if q]
        first=None
        for entry in batch:
            if entry in seen: continue
            seen.add(entry)
            solve(entry)
            checkpoint()
    end=min(2495,elapsed()+360)
    seeds={item["id"]:item for _,item in top[:50]+cube_top}
    for i,item in enumerate(seeds.values()):
        remain=end-elapsed()
        if remain<2: break
        release(item,elapsed()+min(39,remain/(len(seeds)-i)))
        checkpoint()
    checkpoint(True)
    text=("# H34 finite sampled search\n\nVerified controls: "+json.dumps(controls)+
          "\n\nStage counts: "+json.dumps(counts)+"\n\nFloor histogram (width .05): "+json.dumps(hist)+
          "\n\nBest per class with fingerprints: "+json.dumps(bestclass)+
          "\n\nOnly sampled and explicitly solved quartets are covered; unexplored phases/quartets outside that set are not excluded.\n")
    (HOME/"summary.md").write_text(text,encoding="utf8")
    with (HOME/"notebook.md").open("a",encoding="utf8") as f:
        print("\nNumerical: unattended stage counts and endpoints:\n\n"+text,file=f)


if __name__=="__main__":
    main()

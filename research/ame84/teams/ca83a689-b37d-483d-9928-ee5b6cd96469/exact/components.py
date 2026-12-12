"""Quotient the signed-rectangle kernel by its connected Walsh torus."""
import argparse
from collections import Counter
from fractions import Fraction
import itertools
import json
import math
import sqlite3
import time
import traceback

import numpy as np
from pysat.solvers import Solver
from solve import HERE, N, SHAPE, ROOT, Cnf, geometry, records, backbone, characters, r, save_best

KEY = 85848042902006
M = characters.M


def log(*args):
    with (HERE / 'session2.log').open('a', encoding='utf8') as f:
        print(time.strftime('%Y-%m-%d %H:%M:%S'), *args, file=f)


def finding(text):
    p=HERE/'notebook.md'
    if text not in p.read_text(encoding='utf8'):
        with p.open('a',encoding='utf8') as f:
            print('\n*',text,file=f)


def parity(x):
    return x.bit_count() & 1


def saturate(H,track=False):
    W = H.copy()
    Q = 1 << 30
    lim=Q
    if track:
        T=np.eye(len(W),dtype=np.int64)
    piv = []
    for j in range(len(W)):
        while not (W[j:] & 1).any():
            Q //= 2
            assert Q >= M
            W[j:] //= 2
            W[:j] %= Q
            if track:
                T[:j]=(2*T[:j])%lim
        u, v = np.argwhere(W[j:] & 1)[0]
        W[[j, j+u]] = W[[j+u, j]]
        scale=pow(int(W[j,v]), -1, Q)
        W[j] = (W[j]*scale) % Q
        col = W[:,v].copy()
        col[j] = 0
        W = (W-col[:,None]*W[j]) % Q
        if track:
            T[[j,j+u]]=T[[j+u,j]]
            T[j]=T[j]*scale%lim
            T=(T-col[:,None]*T[j])%lim
        piv.append(v)
    assert np.array_equal(W[:,piv], np.eye(len(W)))
    if track:
        D=lim//Q
        assert not ((T@H-D*W)%lim).any()
        return W,np.array(piv),Q,T,D
    return W,np.array(piv),Q


def component_basis(allow):
    P, free = characters.gauge(allow)
    if np.any(P[0]):
        raise ValueError('specialized to homogeneous global identities')
    H = np.array([[1-2*parity(k & x) for x in range(N)] for k in free], np.int64)
    W,piv,_=saturate(H)
    D = (P[1:] - P[1:,piv] @ (W % M)) % M
    assert not (D % (M//2)).any()
    basis = {}
    for row in D:
        v = int.from_bytes(np.packbits(row != 0, bitorder='little').tobytes(),'little')
        while v and (k := v.bit_length()) in basis:
            v ^= basis[k]
        if v:
            basis[v.bit_length()] = v
    B = list(basis.values())
    masks = [sum(((v>>x)&1)<<i for i,v in enumerate(B)) for x in range(N)]
    return free, masks, len(B), (np.array(piv), (W & 1).astype('uint8'))


class Model:
    def __init__(self, planes, allow):
        self.free, self.masks, self.nbits, self.chart = component_basis(allow)
        self.forms = []
        form_id = {}
        blocks = {}
        self.faces=[]
        X = range(N)
        neg = [sum(parity(k&x)<<i for i,k in enumerate(self.free)) for x in X]
        for cut,A in sorted(planes.items()):
            if cut >= 128:
                continue
            B = planes[cut^255]
            ab = [a^b for a in (0,*A) for b in (0,*B)]
            for x in X:
                if any(x > x^h for h in ab):
                    continue
                opts = [set() for _ in range(9)]
                faces=[]
                for d,e in itertools.product(A,B):
                    active = neg[d]&neg[e]
                    lead = active & -active
                    group=[]
                    for h in ab:
                        y = x^h
                        if y != min(y,y^d,y^e,y^d^e):
                            continue
                        minus = neg[y]&active
                        if minus&lead:
                            minus ^= active
                        key = active, minus
                        if key not in form_id:
                            form_id[key] = len(self.forms)
                            self.forms.append(key)
                        i = form_id[key]
                        m = self.masks
                        offset = m[y]^m[y^d]^m[y^e]^m[y^d^e]
                        group.append((i,offset))
                        for j,(u,v) in enumerate(itertools.product(A,B)):
                            if d == u or e == v:
                                opts[j].add((i,offset,int((d==u)!=(e==v))))
                    faces.append(group)
                self.faces.append(faces)
                opts = tuple(sorted(set(tuple(sorted(o)) for o in opts)))
                blocks.setdefault(opts, (cut,x))
        self.blocks = list(blocks)
        self.loc = list(blocks.values())
        self.cols = sorted({i for a,b in self.forms for i in range(len(self.free)) if a>>i&1})

    def equations(self, i):
        a,b = self.forms[i]
        return [((a>>k)&1)*(1-2*((b>>k)&1)) for k in self.cols]


def orbits(model,geo,row,sym):
    G=r.support_from_conf(geo,row['conf'],8,4)[0]
    sig=(1<<np.arange(6)) @ G
    sites=np.array([[0,b,a,a^b] for a,b in sig.reshape(8,2)])
    target={tuple(sorted(s)):i for i,s in enumerate(sites)}
    target_keys=set(target)
    src=sites[:3,[1,2]].ravel()
    coef=np.arange(64)[:,None]>>np.arange(6)&1
    inv=np.argsort(np.bitwise_xor.reduce(coef*src,axis=1))
    assert len(set(np.bitwise_xor.reduce(coef*src,axis=1)))==64
    choices=np.array(list(itertools.product(list(itertools.permutations([1,2,3],2)),repeat=3)))
    masks=np.array(model.masks)
    nb=model.nbits
    basis=(masks[None,:]>>np.arange(nb)[:,None]&1).astype('uint8')
    n=1<<nb
    lookup={np.packbits((np.arange(n)[z]>>np.arange(nb)&1) @ basis % 2).tobytes():z for z in range(n)}
    piv,W=model.chart
    actions={}
    idx=np.arange(N)
    fw=np.array(model.free)
    phys=4**np.arange(7,-1,-1)
    loc=np.full(65536,-1,dtype=int)
    loc[sym@phys]=idx
    pop=np.array([parity(k) for k in range(N)])
    def add(perm,tag):
        linear=perm^perm[0]
        assert len(np.unique(linear))==N and all(np.array_equal(linear[idx^v],linear^linear[v]) for v in (1<<np.arange(10)))
        kk=pop[fw[:,None]&linear[1<<np.arange(10)]]@(1<<np.arange(10))
        assert set(kk)==set(fw)
        T=basis[:,perm]
        rem=T^((T[:,piv]@W)&1)
        im=tuple(lookup[np.packbits(s).tobytes()] for s in rem)
        actions.setdefault(im,tag)
    for v in 1<<np.arange(10):
        add(idx^v,{'shift':int(v)})
    autom=0
    for dest in itertools.permutations(range(8),3):
        dst=sites[np.array(dest)[None,:,None],choices].reshape(-1,6)
        mp=np.bitwise_xor.reduce(coef[None,:,:]*dst[:,None,:],axis=2)[:,inv]
        if len(set(mp[0]))!=64:
            continue
        image=mp[:,sites]
        # Reject non-automorphisms on the first non-frame sites in bulk.
        vals=np.sort(image,axis=2)@np.array([1,64,4096,262144])
        allowed=np.sort(sites,axis=1)@np.array([1,64,4096,262144])
        for j in np.flatnonzero(np.isin(vals,allowed).all(axis=1)):
            autom+=1
            mapped=np.empty_like(sym)
            for i,s in enumerate(image[j]):
                t=target[tuple(sorted(s))]
                lut=np.array([s0.tolist().index(v) for v in s for s0 in [sites[t]]])
                mapped[:,t]=lut[sym[:,i]]
            pi=loc[mapped@phys]
            assert pi.min()>=0 and set(tuple(sorted(s)) for s in image[j])==target_keys
            add(pi,{'frame':dest,'bases':choices[j].tolist()})
    rep={}
    paths={}
    for z in range(n):
        if z in rep:
            continue
        todo=[z]
        rep[z]=z
        while todo:
            v=todo.pop()
            for mapping,tag in actions.items():
                w=0
                for j,q in enumerate(mapping):
                    if v>>j&1:
                        w^=q
                if w not in rep:
                    rep[w]=z
                    paths[w]=(v,tag)
                    todo.append(w)
    assert len(rep)==n
    return rep,paths,autom,len(actions)


def open_db(path=None):
    db=sqlite3.connect(path if path is not None else HERE/'classes.sqlite')
    with db:
        db.execute('create table if not exists component2 (key integer, z integer, status text, evidence text, primary key(key,z))')
        db.execute('create table if not exists core2 (key integer, z integer, terms text, primary key(key,z,terms))')
        db.execute('create table if not exists scan2 (kind integer,start integer,n integer,primary key(kind,start))')
        db.execute('create table if not exists shadow2 (h integer primary key,status text,evidence text)')
        db.execute('create table if not exists branch2 (h integer,z integer,status text,visits integer,evidence text,primary key(h,z))')
    return db


def chart(model):
    H=np.array([model.equations(i) for i in range(len(model.forms))],np.int64).T
    W,piv,Q,T,D=saturate(H,True)
    masks=(1<<np.arange(len(W))) @ (W&1)
    tangent={}
    # A vector of 0,+1,-1 entries gives a deformation that is identically
    # zero at every rectangle with even parity, not merely even there.
    for i in range(len(H)):
        for j,s in [(i,0)]+[(j,s) for j in range(i) for s in (-1,1)]:
            v=H[i]+s*H[j]
            if not np.any(v):
                continue
            if not (v&1).any():
                v=v//2
            if np.max(abs(v))>1:
                continue
            key=int((v[piv]&1)@(1<<np.arange(len(W))))
            assert np.array_equal(np.bitwise_count(masks&key)&1,v&1)
            tangent[key]=(i,j,s)
    return W,piv,masks.tolist(),tangent,Q,T,D


def echelon(eqs,B=()):
    a=dict(B)
    for v in eqs:
        while v>1:
            p=v.bit_length()
            if p not in a:
                a[p]=v
                break
            v^=a[p]
        if v==1:
            return None
    # Reduced echelon is a canonical, hashable subspace key.
    for p in sorted(a):
        x=a[p]
        for q in a:
            if q>p and (a[q]>>(p-1))&1:
                a[q]^=x
    return tuple(sorted(a.items()))


def binary_system(model,masks,z,hom):
    eq=set()
    determinants=set()
    for faces in model.faces:
        cells=[]
        for g in faces:
            row=[(masks[i]<<1)|(0 if hom else parity(z&off)) for i,off in g]
            eq.update(w^row[0] for w in row[1:])
            cells.append(row[0])
        for i in range(3):
            eq.add(cells[3*i]^cells[3*i+1]^cells[3*i+2])
            eq.add(cells[i]^cells[3+i]^cells[6+i])
        determinants.add((cells[0],cells[1],cells[3],cells[4]))
    B=echelon(sorted(eq))
    if B is None:
        return None,[],[]
    def reduce(v):
        for p,w in reversed(B):
            if (v>>(p-1))&1:
                v^=w
        return v
    vars0=sorted(set(range(len(model.cols)))-{p-2 for p,_ in B})
    def shrink(q):
        v=reduce(q)
        return (v&1)|sum(((v>>(j+1))&1)<<(k+1) for k,j in enumerate(vars0))
    rem={tuple(map(shrink,f)) for f in determinants}
    return B,vars0,sorted(rem)


def binary_cnf(B,free,det,hom):
    c=Cnf()
    xs=[c.var() for _ in free]
    cache={0:1,1:-1}
    def linear(m):
        if m not in cache:
            p=m.bit_length()-1
            cache[m]=c.gate(xs[p-1],linear(m^(1<<p)),'xor')
        return cache[m]
    for a,b,d,e in det:
        p=c.gate(linear(a),linear(e),'and')
        q=c.gate(linear(b),linear(d),'and')
        f=c.gate(p,q,'xor')
        c.cnf.append([-f if hom else f])
    # Include unconstrained bits as well so model enumeration is complete.
    c.cnf.extend([[v,-v] for v in xs])
    return c,xs


def extend(B,free,compressed):
    x=sum(((compressed>>k)&1)<<i for k,i in enumerate(free))
    return x | sum(parity((x<<1|1)&q)<<(p-2) for p,q in B)


def truth_chunk(det,hom,start,end):
    a=(np.arange(start,end,dtype=np.uint32)<<1)|1
    for w,x,y,z in det:
        def ev(k):
            return np.bitwise_count(a&k)&1
        a=a[((ev(w)&ev(z))^(ev(x)&ev(y)))==int(not hom)]
        if not len(a):
            break
    return (a>>1).tolist()


def save_phases(planes,sym,ph):
    assert verify(planes,ph)
    state=np.zeros(SHAPE,complex)
    state[tuple(sym.T)]=np.exp(2j*np.pi*np.array(ph,float))/32
    return dict(phases_in_turns=list(map(str,ph)),max_err=save_best(state))


def binary_scan(db,model,z,masks,T,D,pl,sym,hom):
    kind=-1 if hom else z
    B,f,det=binary_system(model,masks,z,hom)
    if B is None:
        assert not hom
        return 'certified none',{'linear_inconsistent':True}
    info=dict(rank=len(B),free=len(f),polynomials=len(det))
    assert len(f)<31
    for start in range(0,1<<len(f),1<<16):
        if db.execute('select 1 from scan2 where kind=? and start=?',(kind,start)).fetchone():
            continue
        vs=truth_chunk(det,hom,start,min(start+(1<<16),1<<len(f)))
        pts=[extend(B,f,v) for v in vs]
        if not hom and pts:
            p=pts[0]
            row=np.array([(p>>i)&1 for i in range(len(T))])@T
            ph=render(model,z,[Fraction(int(v)*M,2*D) for v in row])
            return 'candidate with phases',dict(info,**save_phases(pl,sym,ph))
        with db:
            db.executemany("insert or ignore into shadow2 values (?,'pending','{}')",[(v,) for v in pts if hom and v])
            db.execute('insert into scan2 values (?,?,?)',(kind,start,len(pts)))
    count=db.execute('select sum(n) from scan2 where kind=?',(kind,)).fetchone()[0]
    return ('enumerated' if hom else 'certified none'),dict(info,points=count)


def deflatable(model,H,piv,h,bad,tangents):
    if h in tangents:
        return dict(simple_direction=tangents[h])
    # A numerical rank can only skip a gauge optimization; every positive
    # certificate below is a checked exact vanishing integer matrix product.
    A=H[:,~bad].astype(float)
    gram=A@A.T
    if np.linalg.matrix_rank(gram)==len(H):
        return None
    from sympy import Matrix
    rows=[]
    for v in Matrix(gram.astype(int).tolist()).nullspace():
        den=math.lcm(*(int(x.q) for x in v))
        row=[int(x*den) for x in v]
        if max(map(abs,row))*len(H)>=1<<22:
            continue
        rows.append(row)
    if not rows:
        return None
    J=np.array(rows,np.int64)@H
    assert not J[:,~bad].any()
    try:
        W,_,_=saturate(J)
    except AssertionError:
        # Too many dyadic divisions for this optional deformation witness.
        return None
    keys=(W[:,piv]&1)@(1<<np.arange(len(piv)))
    basis={}
    for j,key in enumerate(keys):
        v=int(key);trace=1<<j
        while v and (p:=v.bit_length()) in basis:
            w,m=basis[p];v^=w;trace^=m
        if v:
            basis[v.bit_length()]=(v,trace)
    v=h;trace=0
    while v and v.bit_length() in basis:
        w,m=basis[v.bit_length()];v^=w;trace^=m
    if v:
        return None
    vec=np.zeros(W.shape[1],np.int64)
    for j in range(len(W)):
        if trace>>j&1:
            vec^=W[j]&1
    assert np.array_equal(vec,bad)
    return dict(null_vectors=rows,selection=trace)


def rapid_screen(model,bad,z,pack):
    cells,opts,offsets,signs=pack
    face=bad[cells]
    active=np.any(face,axis=1)
    if not active.any():
        return None
    F=face[active].reshape(-1,3,3)
    zero_r=~F.any(axis=2)
    zero_c=~F.any(axis=1)
    assert (zero_r.sum(axis=1)==1).all() and (zero_c.sum(axis=1)==1).all()
    axis=3*zero_r.argmax(axis=1)+zero_c.argmax(axis=1)
    i=opts[active,axis].ravel()
    k=offsets[active,axis].ravel()
    s=signs[active,axis].ravel()^(np.bitwise_count(k&z)&1)
    demand=np.zeros((2,len(model.forms)),bool)
    demand[s,i]=True
    pairs=np.flatnonzero(demand[0]&demand[1])
    if len(pairs):
        return {'opposed_form':int(pairs[0]),'forced_blocks':int(active.sum())}
    req=(np.flatnonzero(demand[1])+1).tolist()+(-np.flatnonzero(demand[0])-1).tolist()
    req.sort(key=lambda w:(model.forms[abs(w)-1][0].bit_count(),abs(w)))
    for sub in [req[:96],req[:512],req[::max(1,len(req)//500)]]:
        core,_=circle(model,sub)
        if core:
            return {'mandatory_core':core,'forced_blocks':int(active.sum())}
    return None


def pack_faces(model):
    faces=np.array(model.faces,dtype=np.int32)
    cells=faces[:,:,0,0]
    opts=[];offsets=[];signs=[]
    for j in range(9):
        sel=[i for i in range(9) if i//3==j//3 or i%3==j%3]
        opts.append(faces[:,sel,:,0].reshape(len(faces),20))
        offsets.append(faces[:,sel,:,1].reshape(len(faces),20))
        signs.append(np.broadcast_to(np.repeat(np.array(sel)!=j,4),(len(faces),20)))
    return cells,np.stack(opts,1),np.stack(offsets,1).astype('uint8'),np.stack(signs,1).astype('uint8')


def reduced_blocks(model,z,forbidden=None):
    # One Boolean label for each signed character form: arbitrary when its
    # value is non-real and therefore no chosen template can demand it.
    out = {}
    for block,loc in zip(model.blocks,model.loc):
        opts = set()
        for choice in block:
            if forbidden is not None and any(forbidden[i] for i,m,s in choice):
                continue
            ls = frozenset((i+1)*(1 if s^parity(mask&z) else -1) for i,mask,s in choice)
            if not any(-w in ls for w in ls):
                opts.add(tuple(sorted(ls)))
        bs = tuple(sorted(opts))
        if bs not in out:
            out[bs] = loc
    return out


def circle(model,terms):
    # Eliminate a small set of signed demands. Fast path: find a short
    # inconsistency through a low-dimensional prefix before full elimination.
    eq = ((model.equations(abs(w)-1),np.array([M//2 if w>0 else 0], np.int64),1<<j)
          for j,w in enumerate(terms))
    conflict,sol = characters.eliminate(eq,len(model.cols),0)
    if conflict:
        return [w for j,w in enumerate(terms) if conflict>>j&1],None
    return None,sol[0]


def render(model,z,t):
    # Form convention is 4 times the Walsh coefficient in units of 1/M.
    return [((sum((1-2*parity(x&model.free[k]))*v for k,v in zip(model.cols,t))/4
              + Fraction(M//2*parity(model.masks[x]&z)))/M)%1 for x in range(N)]


def verify(planes, phases):
    for cut,A in planes.items():
        if cut>=128:
            continue
        B = planes[cut^255]
        ab = [a^b for a in (0,*A) for b in (0,*B)]
        for x in range(N):
            if any(x>x^h for h in ab):
                continue
            for a,c in itertools.combinations((0,*A),2):
                h = Counter((phases[x^a^b]-phases[x^c^b])%1 for b in (0,*B))
                if any(h[v]!=h[(v+Fraction(1,2))%1] for v in h):
                    return False
    return True


def attempt(db,model,z,planes,sym,deadline,round_no,forbidden=None,token=None):
    token=z if token is None else token
    blocks = reduced_blocks(model,z,forbidden)
    if () in blocks:
        return 'certified none',{'empty_block':blocks[()]}
    forced=set()
    for b in blocks:
        forced.update(set.intersection(*(set(c) for c in b)))
    if any(-w in forced for w in forced):
        return 'certified none',{'opposed_mandatory_forms':True}
    if forced:
        req=sorted(forced,key=lambda w:(model.forms[abs(w)-1][0].bit_count(),abs(w)))
        # A small UNSAT subset already certifies the unrestricted branch.
        conflict,_=circle(model,req)
        if conflict:
            return 'certified none',{'mandatory_core':conflict}
    counts = Counter(len(b) for b in blocks)
    # Force the smallest option domains early, but keep every block.
    blocks = sorted(blocks,key=lambda b:(len(b),sum(map(len,b))))
    nv = len(model.forms)
    opts = {}
    cnf = []
    for b in blocks:
        sels = []
        for choice in b:
            if choice not in opts:
                nv+=1
                opts[choice]=nv
                cnf.extend([[-nv,w] for w in choice])
            sels.append(opts[choice])
        cnf.append(sels)
    cores = [json.loads(v) for v, in db.execute('select terms from core2 where key=? and z=?',(KEY,token))]
    for c in cores:
        assert circle(model,c)[0]
        cnf.append([-w for w in c])
    start = time.monotonic()
    loops = 0
    rng = np.random.default_rng(998+z+round_no*399)
    info = dict(blocks=len(blocks),options=len(opts),domains=dict(counts),prior=len(cores))
    with Solver(name='cadical195',bootstrap_with=cnf) as sat:
        while time.monotonic()<deadline:
            sat.conf_budget(1800)
            val = sat.solve_limited()
            if val is False:
                return 'certified none',dict(info,cores=len(cores),conflicts=sat.accum_stats()['conflicts'])
            if val is None:
                continue
            m = set(sat.get_model())
            req = set()
            for b in blocks:
                req.update(next(c for c in b if opts[c] in m))
            terms = sorted(req)
            rng.shuffle(terms)
            # Bias some attempts to the sparse Walsh interactions.
            if loops%3!=2:
                terms.sort(key=lambda w:model.forms[abs(w)-1][0].bit_count())
            for lim in [32,96,len(terms)]:
                sub = terms[:lim]
                core,t = circle(model,sub)
                if core:
                    break
                if len(sub)==len(terms):
                    phases=render(model,z,t)
                    assert verify(planes,phases)
                    state=np.zeros(SHAPE,complex)
                    state[tuple(sym.T)] = np.exp(2j*np.pi*np.array(phases,float))/32
                    return 'candidate with phases',dict(info,phases_in_turns=list(map(str,phases)),max_err=save_best(state))
            for _ in range(3):
                rng.shuffle(core)
                core,_ = circle(model,core)
                assert core
            core=sorted(core)
            sat.add_clause([-w for w in core])
            with db:
                db.execute('insert or ignore into core2 values (?,?,?)',(KEY,token,json.dumps(core)))
            cores.append(core)
            loops+=1
    return 'undecided',dict(info,cores=len(cores),seconds=round(time.monotonic()-start,1))


def main(connection=None):
    ap=argparse.ArgumentParser()
    ap.add_argument('--smoke',action='store_true')
    ap.add_argument('--audit',action='store_true',help='rebuild S2 decisions using a fresh in-memory checkpoint')
    args=ap.parse_args([] if connection is not None else None)
    db=open_db() if connection is None else connection
    if args.audit:
        clean=sqlite3.connect(':memory:')
        db.backup(clean)
        db.close()
        db=clean
        with db:
            for name in ('component2','core2','scan2','shadow2','branch2'):
                db.execute('delete from '+name)
            db.execute("update result set status='undecided' where key=?",(KEY,))
    classes=records('classes.jsonl')
    assert {k for k, in db.execute('select key from result')} == set(classes)
    pending = db.execute("select key from result where status='undecided'").fetchall()
    if connection is None:
        assert pending in ([],[(KEY,)])
    if (KEY,) not in pending and not args.smoke:
        log('no undecided class')
        return
    geo=r.Geo(2,6,2)
    row=classes[KEY]
    pl=geometry(geo,row)
    sym=r._sym(r.support_from_conf(geo,row['conf'],8,4)[2],8,2,2)
    path=HERE.parent/'shared_best.npy'
    if not path.exists():
        path=ROOT/'evo'/'best_state.npy'
    x=np.load(path,allow_pickle=False).reshape(SHAPE)
    log('warm',path.name,'max_err',save_best(x),'nonzero',np.count_nonzero(x),
        'survivor mass',float(np.sum(abs(x[tuple(sym.T)])**2)))
    model=Model(pl,backbone.solve_row(geo,row,True))
    n=1<<model.nbits
    log('model',KEY,'Walsh',len(model.free),'active',len(model.cols),'binary rank',model.nbits,
        'forms',len(model.forms),'blocks',len(model.blocks))
    rep,paths,autom,actions=orbits(model,geo,row,sym)
    representatives=sorted(set(rep.values()))
    W,piv,masks,tangents,Q,T,D=chart(model)
    H=np.array([model.equations(i) for i in range(len(model.forms))],np.int64).T
    ma=np.array(masks,np.uint64)
    pack=pack_faces(model)
    log('chart',Q,D,'automorphisms',autom,'distinct actions',actions,'orbits',dict(Counter(rep.values())))
    if args.smoke:
        # Cross-check physical rectangles against the compact model on a
        # random rational assignment, independently of any SAT outcome.
        rng=np.random.default_rng(2)
        t=[Fraction(int(x)) for x in rng.integers(M,size=len(model.cols))]
        for z in [0,n-1]:
            ph=render(model,z,t)
            for b,(cut,x) in zip(model.blocks[:40],model.loc):
                for choice in b[:1]:
                    for i,mask,s in choice:
                        assert len(model.equations(i))==len(t)
                for d,e in itertools.product(pl[cut],pl[cut^255]):
                    delta=(ph[x]+ph[x^d^e]-ph[x^d]-ph[x^e])%1
                    direct=sum(v*(1-2*parity(model.free[k]&x))
                               for k,v in zip(model.cols,t) if parity(model.free[k]&d) and parity(model.free[k]&e))
                    mm=model.masks
                    assert delta==(direct/M+Fraction(parity(z&(mm[x]^mm[x^d]^mm[x^e]^mm[x^d^e])),2))%1
        for z,hom in [(0,True),(0,False),(1,False)]:
            B,f,det=binary_system(model,masks,z,hom)
            if B is None:
                log('det smoke',z,hom,'inconsistent linear identities')
                continue
            c,xx=binary_cnf(B,f,det,hom)
            with Solver(name='cadical195',bootstrap_with=c.cnf) as sat:
                sat.conf_budget(300)
                result=sat.solve_limited()
                log('det smoke',z,hom,len(B),len(f),len(det),result)
                for v in truth_chunk(det,hom,0,64):
                    assert sat.solve(assumptions=[l if v>>j&1 else -l for j,l in enumerate(xx)])
        h=next(iter(tangents))
        bad=(np.bitwise_count(ma&h)&1).astype(bool)
        assert deflatable(model,H,piv,h,bad,tangents)
        log('mandatory smoke',h,rapid_screen(model,bad,0,pack))
        return
    def candidate(info):
        with db:
            db.execute("update result set status='candidate with phases',evidence=? where key=?",(json.dumps(info),KEY))
        log('verified rational candidate',info['max_err'])
        finding(f"**Verified (exact, re-scored):** class {KEY} has a rational phase assignment passing all 2,240 blocks; engine max_err {info['max_err']:.17g}. Reproduce with `& $p -B \"$d\\components.py\" --audit`; exact phases are in `result.evidence`.")
    # A solution from any continuous template system has a dyadic realization:
    # solve the rational linear system with its integer windings; multiplying
    # by its odd denominator part preserves every half-turn RHS.
    for z in representatives:
        if db.execute('select 1 from component2 where key=? and z=?',(KEY,z)).fetchone():
            continue
        status,info=binary_scan(db,model,z,masks,T,D,pl,sym,False)
        if status=='candidate with phases':
            candidate(dict(info,z=z))
            return
        with db:
            db.execute('insert into component2 values (?,?,?,?)',(KEY,z,'real excluded',json.dumps(info)))
        log('real chart',z,status,info)
    _,info=binary_scan(db,model,0,masks,T,D,pl,sym,True)
    log('homogeneous shadow exhausted',info)
    finding(f"**Verified (exact):** the homogeneous determinant system has {info['points']} binary solutions including zero. All eight real-component representatives are excluded. This alone does not exclude nonreal phases. Reproduce with `& $p -B \"$d\\components.py\" --audit`.")
    for h, in db.execute("select h from shadow2 where status='pending' order by h").fetchall():
        bad=(np.bitwise_count(ma&h)&1).astype(bool)
        deform=deflatable(model,H,piv,h,bad,tangents)
        if deform:
            with db:
                db.execute("update shadow2 set status='deflatable',evidence=? where h=?",(json.dumps(deform),h))
            continue
        for z in representatives:
            if db.execute('select 1 from branch2 where h=? and z=?',(h,z)).fetchone():
                continue
            cert=rapid_screen(model,bad,z,pack)
            with db:
                db.execute('insert into branch2 values (?,?,?,?,?)',(h,z,'certified none' if cert else 'undecided',0,json.dumps(cert)))
        with db:
            db.execute("update shadow2 set status='branched' where h=?",(h,))
        log('shadow',h,db.execute('select status,count(*) from branch2 where h=? group by status',(h,)).fetchall())
    while True:
        todo=db.execute("select h,z,visits from branch2 where status='undecided' order by visits,h,z").fetchall()
        if not todo:
            assert db.execute("select count(*) from shadow2 where status='pending'").fetchone()==(0,)
            proof=dict(method='determinant shadows and unrestricted conditional circle CSP',
                       orbits=rep,orbit_paths=paths,real_cases=len(representatives),
                       shadows=db.execute('select status,count(*) from shadow2 group by status').fetchall(),
                       conditional=db.execute('select status,count(*) from branch2 group by status').fetchall())
            with db:
                db.execute('update result set status=?,evidence=? where key=?',
                           ('certified none',json.dumps(proof),KEY))
            log('all components certified none',KEY,proof['shadows'],proof['conditional'])
            finding(f"**Verified (exact):** all dyadic shadow branches for {KEY} were excluded or deflated ({proof['shadows']}; conditional cases {proof['conditional']}). This completes exclusion on the 1,579 supplied representatives only. Replay `& $p -B \"$d\\components.py\" --audit`.")
            return
        for h,z,visits in todo:
            bad=(np.bitwise_count(ma&h)&1).astype(bool)
            status,info=attempt(db,model,z,pl,sym,time.monotonic()+min(150,15+12*visits),visits,bad,z+n*(h+1))
            with db:
                db.execute('update branch2 set status=?,visits=?,evidence=? where h=? and z=?',(status,visits+1,json.dumps(info),h,z))
                if status=='candidate with phases':
                    candidate(dict(info,h=h,z=z))
            log('conditional',h,z,status,str(info)[:250])
            if status=='candidate with phases':
                return


if __name__=='__main__':
    try:
        main()
    except Exception:
        log(traceback.format_exc())
        raise SystemExit(1)

"""Lazy exact SAT + circle/finite-group elimination for F4(a) template choices."""
from fractions import Fraction
import ctypes
import itertools
import json
from math import gcd
import time

from phase import N, ALL, ONES, bits, np
from global_phase import fixed, ip
from local_phase import dll, setup
from pysat.solvers import Solver

M = 4096


def gauge(allow):
    rel = fixed(allow)
    assert setup(10,len(rel),np.array(rel,dtype=np.int32,order='C'))
    dll.torus_param.argtypes = [ip]
    P = np.empty((N+1,N),dtype=np.int32)
    n = dll.torus_param(P)
    assert n > 0
    free = ALL
    for d,e,_ in rel:
        free &= ~(ONES[d] & ONES[e])
    return P[:n],list(bits(free))


def bezout(a,b):
    x,y,u,v = 1,0,0,1
    while b:
        q,r = divmod(a,b)
        a,b = b,r
        x,u = u,x-q*u
        y,v = v,y-q*v
    return (a,x,y) if a>0 else (-a,-x,-y)


def combine(A,a,B,b):
    # First columns multiply circle-valued parameters: do not reduce these mod M.
    F,R,S = A
    G,T,V = B
    return ([a*i+b*j for i,j in zip(F,G)],(a%M*R+b%M*T)%M,S|V)


def eliminate(eqs,nreal,nfinite):
    real = {}
    finite = {}
    for F,R,src in eqs:
        row = (F,R,src)
        for j in range(nreal):
            b = row[0][j]
            if not b:
                continue
            if j not in real:
                real[j] = row
                break
            other = real[j]
            a = other[0][j]
            if b%a == 0:
                row = combine(row,1,other,-(b//a))
            else:
                g,u,v = bezout(a,b)
                real[j] = combine(other,u,row,v)
                row = combine(row,a//g,other,-(b//g))
        else:
            todo = [(0,row[1],row[2])]
            while todo:
                start,v,src = todo.pop()
                for j in range(start,nfinite):
                    a = int(v[j])
                    if not a:
                        continue
                    step = gcd(a,M)
                    if j not in finite or step < finite[j][0][j]:
                        w = (v*pow(a//step,-1,M))%M
                        old = finite.get(j)
                        finite[j] = w,src
                        if step>1:
                            todo.append((j+1,(w*(M//step))%M,src))
                        if old is None:
                            break
                        v,src = old
                    w,s = finite[j]
                    v = (v-(int(v[j])//int(w[j]))*w)%M
                    src |= s
                else:
                    if v[-1]:
                        return src,None
    z = np.zeros(nfinite,dtype=np.int64)
    for j in sorted(finite,reverse=True):
        row,_ = finite[j]
        rhs = int((row[-1] - row[:-1]@z)%M)
        assert rhs%row[j] == 0
        z[j] = rhs//row[j]
    t = [Fraction(0)]*nreal
    for j in sorted(real,reverse=True):
        F,R,_ = real[j]
        rhs = Fraction(int(R[-1]-R[:-1]@z)) - sum(a*v for a,v in zip(F,t) if a)
        t[j] = (rhs/F[j])%M
    return 0,(t,z)


def collisions(forms,cnf,nv):
    """Share exact values of repeated pair-sums, including doubled rectangles."""
    items = sorted(forms.items(),key=lambda z:sum(map(abs,z[0][0])))[:420]
    V = np.array([(*F,*R) for (F,R),D in items],dtype=np.int16)
    m = len(items[0][0][0])
    groups = {}
    def key(v):
        # Compare byte encodings only to pick a reproducible orientation.
        n = -v
        n[m:] %= M
        a,b = v.tobytes(),n.tobytes()
        return (a,1) if a<=b else (b,-1)
    direct = {}
    for i,(_,D) in enumerate(items):
        k,s=key(V[i])
        direct[k]={(s*r)%M:l for r,l in D.items()}
    for i in range(len(V)):
        for sign in [1,-1]:
            W = V[:i+int(sign==1)]*sign + V[i]
            W[:,m:] %= M
            for j,w in enumerate(W):
                k,s=key(w)
                groups.setdefault(k,[]).append((i,j,sign,s))
    for k,g in groups.items():
        if len(g)==1 and k not in direct and any(k):
            continue
        ds=direct.get(k,{}).copy()
        for i,j,sign,s in g:
            for r,a in items[i][1].items():
                for t,b in items[j][1].items():
                    if i==j and a!=b:
                        continue
                    rhs=s*(r+sign*t)%M
                    if not any(k):
                        if rhs:
                            cnf.append([-a,-b])
                        continue
                    if rhs not in ds:
                        nv+=1
                        cnf.extend([[-nv,-v] for v in ds.values()])
                        ds[rhs]=nv
                    if ds[rhs] not in (a,b):
                        cnf.append([-a,-b,ds[rhs]])
    return nv


def solve(pl,allow,blocks,count,seconds,seed,report,certificate,replay=False,boolean_audit=None):
    P,free = gauge(allow)
    # Write theta = P_0 + sum P_i*z_i + sum chi_k*t_k/4 (units of 1/M).
    # Only frequencies activated by a cut rectangle need t_k.
    active = 0
    for cut,A in pl.items():
        for d,e in itertools.product(A,pl[cut^255]):
            active |= ONES[d]&ONES[e]
    free = [k for k in free if active>>k&1]
    char = np.array([[1-2*((k&x).bit_count()%2) for x in range(N)] for k in free],dtype=int).reshape(-1,N)
    forms = {}
    equations = {}
    axes = []
    locations = []
    seen_blocks = set()
    cnf = []
    nv = 0
    for x,A,B,ab in blocks(pl,count):
        opts = {(u,v):set() for u in A for v in B}
        for d,e in itertools.product(A,B):
            for h in ab:
                y = x^h
                if y != min(y,y^d,y^e,y^d^e):
                    continue
                F = tuple(int(char[i,y]) if (k&d).bit_count()%2 and (k&e).bit_count()%2 else 0
                          for i,k in enumerate(free))
                R = (P[:,y]+P[:,y^d^e]-P[:,y^d]-P[:,y^e])%M
                # Normalize conjugates, and absorb the known affine offset into RHS.
                vec = (F,tuple(R[1:].tolist()))
                neg = (tuple(-f for f in F),tuple(((-R[1:])%M).tolist()))
                conj = neg < vec
                if conj:
                    vec = neg
                D = forms.setdefault(vec,{})
                for (u,v),ls in opts.items():
                    if u!=d and v!=e:
                        continue
                    s = int((u==d)!=(v==e))
                    rhs = (M//2*s-int(R[0]))%M
                    if conj:
                        rhs=(-rhs)%M
                    if rhs not in D:
                        nv+=1
                        for w in D.values():
                            cnf.append([-nv,-w])
                        D[rhs]=nv
                        equations[nv] = (list(vec[0]),np.array([*vec[1],rhs],dtype=np.int64))
                    ls.add(D[rhs])
        block = tuple(sorted(set(tuple(sorted(ls)) for ls in opts.values())))
        if block in seen_blocks:
            continue
        seen_blocks.add(block)
        choices=[]
        group=[]
        for ls in block:
            nv+=1
            choices.append(nv)
            cnf.extend([[-nv,w] for w in sorted(ls)])
            group.append((nv,ls))
        axes.append(group)
        if boolean_audit is not None:
            locations.append((x,list(A),list(B)))
        cnf.append(choices)
    nv = collisions(forms,cnf,nv)
    start = time.monotonic()
    rng=np.random.default_rng(seed)
    info = dict(blocks=count,free=len(free),parameters=len(P)-1,forms=len(forms),
                equations=len(equations),distinct_blocks=len(axes),branches=0,seed=seed)
    with Solver(name='cadical195',bootstrap_with=cnf) as sat:
        cores=[]
        if replay:
            cert=json.loads(certificate.read_text())
            assert cert['blocks']==count
            for core in cert['theory_cores']:
                assert eliminate(((*equations[w],1<<i) for i,w in enumerate(core)),len(free),len(P)-1)[0]
                sat.add_clause([-w for w in core])
            assert sat.solve() is False
            if boolean_audit is not None:
                info.update(boolean_audit(cnf,axes,cert['theory_cores'],locations))
            return 'certified none',dict(info,replayed_cores=len(cert['theory_cores']))
        while time.monotonic()-start < seconds:
            sat.conf_budget(3000)
            result=sat.solve_limited()
            if result is False:
                tmp=certificate.with_suffix('.partial')
                tmp.write_text(json.dumps({'blocks':count,'theory_cores':cores},separators=(',',':')))
                tmp.replace(certificate)
                return 'certified none',info
            if result is None:
                continue
            model=set(sat.get_model())
            req=sorted(set().union(*(next(ls for sel,ls in group if sel in model) for group in axes)))
            rng.shuffle(req)
            info['branches']+=1
            conflict,sol=eliminate(((*equations[w],1<<i) for i,w in enumerate(req)),len(free),len(P)-1)
            if conflict:
                core=[req[i] for i in bits(conflict)]
                for _ in range(3):
                    if len(core)<=3:
                        break
                    rng.shuffle(core)
                    mask,_=eliminate(((*equations[w],1<<i) for i,w in enumerate(core)),len(free),len(P)-1)
                    assert mask
                    core=[core[i] for i in bits(mask)]
                sat.add_clause([-w for w in core])
                cores.append(core)
                continue
            t,z=sol
            for w in req:
                F,R=equations[w]
                assert (sum(a*b for a,b in zip(F,t))+int(R[:-1]@z)-int(R[-1]))%M==0
            turns = (P[0].astype(np.int64)+z@P[1:])%M
            rational = [((Fraction(int(v))+sum(int(a)*b for a,b in zip(char[:,x],t))/Fraction(4))/M)%1
                        for x,v in enumerate(turns)]
            err=report(rational)
            info['max_err']=err
            if count == 64:
                info['phases_in_turns']=[str(v) for v in rational]
                return 'candidate with phases',info
            info['partial_feasible']=True
            break
    return 'undecided',info

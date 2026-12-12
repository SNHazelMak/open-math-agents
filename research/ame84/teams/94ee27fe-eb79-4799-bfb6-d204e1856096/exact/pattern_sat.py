"""Exact UNSAT certificates via modular parity projections of all block templates."""
from collections import Counter
import ctypes
import functools
import itertools as it
import json
import sys
from phase import HERE,N,ALL,ONES,bits,layout,initial,propagate,r,np
from global_phase import fixed,ip
from local_phase import templates,null_rows
from pysat.solvers import Solver
import backbone

dll=ctypes.CDLL(str(HERE/'torus.dll'))
dll.torus_setup.argtypes=[ctypes.c_int,ctypes.c_int,ip]
dll.torus_param.argtypes=[ip]


def gauge(allow):
    rel=fixed(allow)
    if not dll.torus_setup(10,len(rel),np.array(rel,dtype=np.int32,order='C')):
        return None,None
    P=np.empty((N+1,N),dtype=np.int32)
    k=dll.torus_param(P)
    assert k>0
    P=P[:k]
    ii=np.arange(N)
    for d,e,s in rel:
        rect=P+P[:,ii^d^e]-P[:,ii^e]-P[:,ii^d]
        assert np.all((rect[0]-s*2048)%4096==0) and np.all(rect[1:]%4096==0)
    free=ALL
    for d,e,_ in rel:
        free &= ALL ^ (ONES[d] & ONES[e])
    return P,list(bits(free))


class Cnf:
    def __init__(self,n):
        self.n=n
        self.cnf=[]
        self.xors={}
        self.false=self.alloc()
        self.cnf.append([-self.false])

    def alloc(self):
        self.n+=1
        return self.n

    def xor(self,a,b):
        k=tuple(sorted((a,b)))
        if k not in self.xors:
            c=self.alloc()
            self.xors[k]=c
            self.cnf.extend([[-a,-b,-c],[-a,b,c],[a,-b,c],[a,b,-c]])
        return self.xors[k]

    def linear_form(self,terms):
        if not len(terms):
            return self.false
        while len(terms)>1:
            terms=[self.xor(a,b) for a,b in zip(terms[::2],terms[1::2])] + (terms[-1:] if len(terms)%2 else [])
        return terms[0]


def systems(P,free,planes,blocks):
    for t,A in sorted(planes.items()):
        if t>=128:
            continue
        B=planes[t^255]
        pairs=list(it.product(A,B)); d,e=np.array(pairs).T
        F=np.array([[((a&k).bit_count()%2)*((b&k).bit_count()%2) for k in free] for a,b in pairs],dtype=np.int32)
        opts=[]
        for s,m in templates(A,B):
            L=null_rows(np.column_stack([F,m]))
            opts.append((s,L))
        subgroup=[a^b for a in (0,*A) for b in (0,*B)]
        for ix,x in enumerate(x for x in range(N) if all(x<=x^v for v in subgroup)):
            if ix>=blocks:
                break
            R=(P[:,x,None]+P[:,x^d^e]-P[:,x^d]-P[:,x^e]).T
            yield [(L@R[:,1:]%4096,(L@(s*2048-R[:,0]))%4096) for s,L in opts]


def parity_clauses(c,A,rhs):
    out=[]
    A=A.copy();rhs=rhs.copy()
    # Row reduction exposes parity consequences hidden by more divisible constraints.
    while len(A):
        gb=np.gcd.reduce(A,axis=1,initial=4096)
        if np.any(rhs%gb):
            return None
        j=int(np.argmin(gb))
        g=gb[j]
        if g==4096:
            break
        row=A[j]; b=rhs[j]
        k=int(np.flatnonzero((row//g)%2)[0])
        inv=pow(int(row[k]//g),-1,4096)
        out.append(c.linear_form((np.flatnonzero((row//g)%2)+1).tolist())*(1 if (b//g)%2 else -1))
        mul=(A[:,k]//g * inv)%4096
        A=(A-mul[:,None]*row)%4096;rhs=(rhs-mul*b)%4096
        A=np.delete(A,j,axis=0);rhs=np.delete(rhs,j)
    return tuple(sorted(set(out)))


def build(P,free,planes,blocks):
    c=Cnf(len(P)-1)
    seen=set()
    for opts in systems(P,free,planes,blocks):
        sols=set()
        for A,b in opts:
            a=parity_clauses(c,A,b)
            if a is not None:
                sols.add(a)
        key=tuple(sorted(sols))
        if key in seen:
            continue
        seen.add(key)
        if () in sols:
            continue
        choices=[]
        for ls in key:
            g=c.alloc();choices.append(g)
            for l in ls:
                c.cnf.append([-g,l])
        c.cnf.append(choices)
    return c


def rowcheck(geo,row,blocks):
    allow=backbone.solve_row(geo,row,True)
    P,free=gauge(allow)
    planes=layout(geo,row['conf'])
    c=build(P,free,planes,blocks)
    with Solver(name='cadical195',bootstrap_with=c.cnf) as sat:
        sat.conf_budget(30000)
        result=sat.solve_limited()
        return dict(key=row['key'], status={True:'undecided',False:'unsat',None:'limit'}[result], blocks_per_cut=blocks,
                    free=len(free),parameters=len(P)-1,vars=c.n,clauses=len(c.cnf),conflicts=sat.accum_stats()['conflicts'])


if __name__=='__main__':
    blocks=int(sys.argv[1]) if len(sys.argv)>1 else 1
    geo=r.Geo(2,6,2)
    cls={o['key']:o for o in map(json.loads,(HERE/'classes.jsonl').read_text().splitlines())}
    dest=HERE/f'pattern_{blocks}.jsonl'
    done={json.loads(l)['key'] for l in dest.read_text().splitlines()} if dest.exists() else set()
    for line in (HERE/'global_phase.jsonl').read_text().splitlines():
        rr=json.loads(line);k=rr['key']
        if rr['status']!='undecided' or k in done:
            continue
        cert=rowcheck(geo,cls[k],blocks)
        with dest.open('a') as f:
            f.write(json.dumps(cert)+'\n')
        print(cert,flush=True)

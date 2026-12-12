"""Probe all nine F4(a) coordinate choices against a global lattice, then propagate."""
from collections import Counter
import ctypes
import itertools as it
import json
import sys
from phase import HERE, N, ALL, ONES, bits, layout, initial, propagate, r, np
from global_phase import fixed, native, ip
import backbone

dll=ctypes.CDLL(str(HERE/'torus.dll'))
setup=dll.torus_setup
setup.argtypes=[ctypes.c_int,ctypes.c_int,ip]
local=dll.torus_local
local.argtypes=[ctypes.c_int,ip]


def rectangles(A,B,codes=None):
    p=list(it.product(A,B))
    R=np.zeros((9,N),dtype=np.int32)
    for i,(d,e) in enumerate(p):
        np.add.at(R[i],[0,d,e,d^e],[1,-1,-1,1])
    return p,R


def templates(A,B):
    p=list(it.product(A,B))
    for u,v in p:
        # Two compatible real endpoints, differing by a sign on the free corner.
        pi={u:v}
        pi.update(zip([a for a in A if a!=u],[b for b in B if b!=v]))
        s=np.array([int(pi[a]!=b) for a,b in p],dtype=np.int32)
        m=np.array([int(a!=u and b!=v) for a,b in p],dtype=np.int32)
        yield s,m


def null_rows(C):
    # A rational basis suffices for the necessity test: clearing denominators only weakens it.
    if C.size==0 or not C.any():
        return np.eye(C.shape[0],dtype=np.int32)
    from sympy import Matrix, ilcm
    M=Matrix(np.unique(C,axis=1).T.tolist())
    L=[]
    for b in M.nullspace():
        den=ilcm(*[v.q for v in b])
        L.append([int(den*v) for v in b])
    return np.array(L,dtype=np.int32).reshape(-1,C.shape[0])


def probe_rows(R,free,offsets, m=None):
    C=free if m is None else np.column_stack([free,m])
    L=null_rows(C)
    if len(L)==0:
        return True
    eq=np.column_stack([L@R, ((L@offsets)%2)*2048]).astype(np.int32,order='C')
    return bool(local(len(eq),eq))


def rowcheck(geo,row):
    allow=backbone.solve_row(geo,row,True)
    planes=layout(geo,row['conf'])
    rounds=0
    while True:
        cert=propagate(allow)
        if cert:
            return dict(reason='spectrum',rounds=rounds)
        rel=fixed(allow)
        if not setup(10,len(rel),np.array(rel,dtype=np.int32,order='C')):
            return dict(reason='global_lattice',rounds=rounds)
        uncovered=ALL
        for d,e,_ in rel:
            uncovered &= ALL ^ (ONES[d] & ONES[e])
        freefreq=list(bits(uncovered))
        changed=False
        opts_hist=[]
        for t,A in sorted(planes.items()):
            if t>127:
                continue
            B=planes[t^255]
            pairs,R=rectangles(A,B)
            free=np.array([[((d&k).bit_count()%2)*((e&k).bit_count()%2) for k in freefreq]
                           for d,e in pairs],dtype=np.int32)
            opts=[]
            for s,m in templates(A,B):
                if probe_rows(R,free,s,m):
                    opts.append((s,m))
            if not opts:
                return dict(reason='no_block_template',cut=t,rounds=rounds,free=len(freefreq))
            opts_hist.append(len(opts))
            for j,(d,e) in enumerate(pairs):
                values=set()
                for s,m in opts:
                    if not m[j]:
                        values.add(int(s[j]))
                    else:
                        values.update([0,1,2])
                if len(values)==1:
                    v=values.pop()
                else:
                    # Check if the lattice itself fixes this rectangle even outside the template test.
                    if free[j].any():
                        continue
                    # Query the order of its value: testing just +/- would miss nonreal phases.
                    # The possible values form an affine subgroup of Z/4096; every subgroup
                    # of size >= 2 contains the shift 2048. Thus a possible sign with its
                    # other sign impossible proves that the first sign is fixed exactly.
                    ok=[probe_rows(R[j:j+1],free[j:j+1],np.array([k])) for k in [0,1]]
                    if ok.count(True)!=1:
                        continue
                    v=ok.index(True)
                for a,b in [(d,e),(e,d)]:
                    nxt=allow[a] & (ONES[b] if v else (ALL ^ ONES[b]))
                    if nxt!=allow[a]:
                        allow[a]=nxt
                        changed=True
        rounds+=1
        if not changed:
            return dict(reason='undecided',rounds=rounds,free=len(freefreq),opts=dict(Counter(opts_hist)))


if __name__=='__main__':
    geo=r.Geo(2,6,2)
    cls={o['key']:o for o in map(json.loads,(HERE/'classes.jsonl').read_text().splitlines())}
    dest=HERE/'local_phase.jsonl'
    done={json.loads(l)['key'] for l in dest.read_text().splitlines()} if dest.exists() else set()
    for line in (HERE/'global_phase.jsonl').read_text().splitlines():
        rr=json.loads(line); k=rr['key']
        if rr['status']!='undecided' or k in done:
            continue
        cert=rowcheck(geo,cls[k]);cert['key']=k
        with dest.open('a') as f:
            f.write(json.dumps(cert)+'\n')
        print(cert,flush=True)

"""c14 draft_2: exact check of Lemma 1(i) (parity formula) and Lagrangian cover count.
Exact arithmetic: elements of Z[omega] stored as integer coefficient vectors mod (1+w+...+w^4)."""
import itertools, time
t0=time.process_time()
p=5
def canon(v):  # reduce coefficient vector of sum c_k w^k to canonical form with c_4=0
    c=v[4]; return tuple(v[k]-c for k in range(5))
def D(a,b):  # single-qudit D_{a,b}=w^{3ab} X^a Z^b as dict (row,col)->exponent
    M={}
    for x in range(p):  # X^a Z^b |x> = w^{bx}|x+a>
        M[((x+a)%p,x)]=(3*a*b+b*x)%p
    return M
ok=True
for (a,b) in itertools.product(range(p),repeat=2):
    # LHS: sum_z w^{[w,z]} D_z, [w,z]=a*b'-b*a'
    S={}
    for (a2,b2) in itertools.product(range(p),repeat=2):
        e0=(a*b2-b*a2)%p
        for (r,c),e in D(a2,b2).items():
            v=S.setdefault((r,c),[0]*5); v[(e0+e)%p]+=1
    # RHS: 5 * D_{-2w} Pi
    Dm=D((-2*a)%p,(-2*b)%p); R={}
    for x in range(p):  # Pi|x>=|-x>, then D
        y=(-x)%p
        for (r,c),e in Dm.items():
            if c==y:
                v=R.setdefault((r,x),[0]*5); v[e]+=5
    for key in set(S)|set(R):
        if canon(S.get(key,[0]*5))!=canon(R.get(key,[0]*5)): ok=False
print("Lemma 1(i) single-qudit exact: sum_z w^{[w,z]} D_z = 5 D_{-2w} Pi for all 25 w:",ok)
# Lagrangians of F_5^4 with [z,w]=z0w2+z1w3-z2w0-z3w1
def sym(z,w): return (z[0]*w[2]+z[1]*w[3]-z[2]*w[0]-z[3]*w[1])%p
vecs=[v for v in itertools.product(range(p),repeat=4) if any(v)]
planes=set()
for u in vecs:
    for v in vecs:
        if sym(u,v)==0:
            span=frozenset(tuple((i*u[k]+j*v[k])%p for k in range(4)) for i in range(p) for j in range(p))
            if len(span)==25: planes.add(span)
cover={v:0 for v in vecs}
for L in planes:
    for v in L:
        if any(v): cover[v]+=1
print("number of Lagrangians:",len(planes),"; cover counts of nonzero vectors:",set(cover.values()))
print("CPU %.1f s"%(time.process_time()-t0))

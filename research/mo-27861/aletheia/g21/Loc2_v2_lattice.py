# Loc2 verifier part 2: theta^2 eigenspaces; theta-stable uniform lattice at p=3,5,7.
from fractions import Fraction as F
import pickle
d=pickle.load(open('Loc2_v1_lie.pkl','rb'))
n=41
T=[[{k:F(a,b) for k,(a,b) in d['T'][i][j].items()} for j in range(n)] for i in range(n)]
TH=[[F(a,b) for a,b in col] for col in d['TH']]
E=[[F(int(i==k)) for i in range(n)] for k in range(n)]
def add(u,v): return [a+b for a,b in zip(u,v)]
def sc(c,u): return [c*a for a in u]
def apply(Mc,v):
    z=[F(0)]*n
    for i,a in enumerate(v):
        if a: z=add(z,sc(a,Mc[i]))
    return z
def br(u,v):
    z=[F(0)]*n
    for i,a in enumerate(u):
        if not a: continue
        for j,b in enumerate(v):
            if not b: continue
            for k,c in T[i][j].items(): z[k]+=a*b*c
    return z
TH2=[apply(TH,TH[i]) for i in range(n)]
plus=[k-2 for k in range(3,n) if TH2[k]==E[k]]
minus=[k-2 for k in range(3,n) if TH2[k]==sc(-1,E[k])]
other=[k-2 for k in range(3,n) if k-2 not in plus and k-2 not in minus]
print("theta^2=+1 on x_k for k in",plus)
print("theta^2=-1 on x_k for k in",minus)
print("theta^2 neither on basis x_k:",other)
def val(x,p):
    if x==0: return 10**9
    v=0; a,b=x.numerator,x.denominator
    while a%p==0: a//=p; v+=1
    while b%p==0: b//=p; v-=1
    return v
def lattice_basis(gens,p):
    # Z_(p)-echelon basis of the lattice spanned by gens (full rank assumed)
    rows=[g[:] for g in gens]; basis=[]
    for c in range(n):
        cand=[r for r in rows if r[c]!=0]
        if not cand: continue
        piv=min(cand,key=lambda r:val(r[c],p))
        rows=[r for r in rows if r is not piv]
        new=[]
        for r in rows:
            if r[c]!=0: r=add(r,sc(-r[c]/piv[c],piv))
            new.append(r)
        rows=new; basis.append(piv)
    assert len(basis)==n
    return basis
def coords(basis,v):
    # solve v = sum c_i basis_i (basis upper-triangular by construction order of pivots)
    v=v[:]; cs=[F(0)]*n
    piv=[next(c for c in range(n) if b[c]!=0 and all(bb[c]==0 for bb in basis[:0])) for b in basis]
    # pivot column of basis i is the first nonzero column
    piv=[next(c for c in range(n) if b[c]!=0) for b in basis]
    for i,b in enumerate(basis):
        c=v[piv[i]]/b[piv[i]]; cs[i]=c; v=add(v,sc(-c,b))
    assert not any(v)
    return cs
for p in [3,5,7]:
    gens=[]
    for k in range(n):
        v=E[k]
        for t in range(4):
            gens.append(v); v=apply(TH,v)
    A=lattice_basis(gens,p)
    # theta-stability
    st=min(val(c,p) for b in A for c in coords(A,apply(TH,b)))
    # bracket defect: [A,A] subset p^m A with m = min valuation
    m=min(val(c,p) for i in range(n) for j in range(i+1,n) for c in coords(A,br(A[i],A[j])))
    s=max(0,1-m)  # [p^sA,p^sA]=p^{2s}[A,A] subset p^{s+m}(p^sA) ; need s+m>=1
    print(f"p={p}: theta-stable min val={st} (>=0 ok); [A,A] in p^{m} A; uniform after scaling s={s}")

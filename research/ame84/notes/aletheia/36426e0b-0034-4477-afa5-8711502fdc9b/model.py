"""Exact sparse encoding. Indices are 16-bit binary words in C order, two bits/site."""
from frame import *
from collections import Counter

# Triples (a,b,k) mean X^a Z^b |v> = i^k |v>; X precedes Z in matrix notation.
GENS = [(0,12699,2),(0,39729,2),(4097,2430,2),(68,18224,2),(10,7217,2),
        (49155,217,3),(43010,6647,2),(33795,261,3),(41474,6180,2),
        (41220,22053,1),(8320,18480,0),(32800,135,2),(40980,2214,3)]
REPS = [1,5,16,20,34,38,51,55]
V0 = np.array([1,1,1j,1j,-1j,1,-1,1j])
V1 = np.array([0,1+1j,0,1+1j,-1-1j,0,-1-1j,0])
PAR = np.array([i.bit_count()%2 for i in range(65536)], dtype=np.int16)
def charts():
    cls = np.full(65536,-1,dtype=np.int16)
    ph = np.zeros(65536,dtype=np.int16)
    for j,r in enumerate(REPS):
        x=np.array([r]); p=np.array([0])
        for a,b,k in GENS:
            if a:
                p=np.r_[p,(p+2*PAR[x&b]-k)%4]
                x=np.r_[x,x^a]
        assert len(set(x))==2048 and (cls[x]<0).all()
        cls[x],ph[x]=j,p
    for a,b,k in GENS:
        x=np.nonzero(cls>=0)[0]
        assert (cls[x^a]==cls[x]).all() and ((ph[x]+2*PAR[x&b]-k-ph[x^a])%4==0).all()
    return cls,ph

CLS,PH=charts()
def vals():
    d=np.sqrt(2-np.sqrt(3))/2
    b=(np.sqrt(1/2-3*d*d)-d)/2
    return V0*d+V1*b

def coeffs(v):
    a=np.zeros(65536,complex); x=CLS>=0
    a[x]=v[CLS[x]]*(1j)**PH[x]
    return a

def encode(v):
    return coeffs(v)/np.sqrt(2048)

def kernel(rows,n):
    a=list(map(int,rows)); k=0; piv=[]
    for i in range(n):
        j=next((j for j in range(k,len(a)) if (a[j]>>i)&1),None)
        if j is None:continue
        a[j],a[k]=a[k],a[j]
        for j in range(len(a)):
            if j!=k and a[j]>>i&1:a[j]^=a[k]
        piv.append(i);k+=1
    return [(1<<i)+sum(((a[j]>>i)&1)<<p for j,p in enumerate(piv)) for i in range(n) if i not in piv]

def span(rows):
    v=[0]
    for a in rows:v.extend([x^a for x in v])
    return v

def normalizer(c):
    bits=[2*(7-i)+j for i in c for j in range(2)]
    n=len(bits)
    def compact(z):
        return sum(((z>>k)&1)<<j for j,k in enumerate(bits))
    def lift(z):
        return sum(((z>>j)&1)<<k for j,k in enumerate(bits))
    rows=[compact(b)|(compact(a)<<n) for a,b,_ in GENS]
    return [(lift(p),lift(p>>n)) for p in span(kernel(rows,2*n))]

def logical(a,b):
    m=np.zeros((8,8),complex)
    for i,x in enumerate(REPS):
        assert CLS[x^a]>=0
        m[CLS[x^a],i]=1j**int((2*PAR[x&b]-PH[x^a]+(a&b).bit_count())%4)
    assert np.array_equal(m,m.conj().T)
    return m

def polynomial(c):
    # Gaussian integer arithmetic is exact in complex128 for these tiny coefficients.
    coef=np.zeros(5,np.int64)
    for a,b in normalizer(c):
        if a==b==0:continue
        m=logical(a,b)
        p=np.array([np.vdot(V0,m@V0),np.vdot(V1,m@V0)+np.vdot(V0,m@V1),np.vdot(V1,m@V1)])
        assert np.all(p.imag==0) and np.array_equal(p.real,np.rint(p.real))
        p=p.real.astype(np.int64)
        coef+=np.convolve(p,p)
    return tuple(map(int,coef))

if __name__=="__main__":
    import sympy as sp
    for v in (V0,V1):
        y=coeffs(v)
        assert np.array_equal(sym(y),-1j*y)
    print("Both integer basis vectors satisfy T=-i.")
    u=sp.symbols('u', real=True)
    assert sp.Poly(4*u**2*(1+u)**2-3,u).is_irreducible
    norm=8*(u*u+u+1)
    print("norm",norm)
    cnt=Counter(polynomial(c) for c in CUTS)
    qs=[sp.factor(sum(v*u**i for i,v in enumerate(p))) for p in cnt]
    for p,q in zip(cnt,qs):print(cnt[p],q,"/ norm^2")
    d=sp.sqrt(2-sp.sqrt(3))/2
    t=(sp.sqrt(sp.Rational(1,2)-3*d*d)/d-1)/2
    for q in qs:
        # Reduce in Q(sqrt(3),t), using norm(t)=1/d^2, or check by a minimal polynomial.
        diff=(q/norm**2-(2*sp.sqrt(3)-3)**2).subs(u,t)
        assert sp.minimal_polynomial(diff,u)==u
    print("Exact cut equality verified for the radical parameter.")
    bytriple={}
    for c in combinations(range(8),3):
        p=polynomial(c)
        if any(p):bytriple[c]=p
    print("nonzero triples",bytriple)
    print("proper one/two polynomial all zero",all(not any(polynomial(c)) for k in (1,2) for c in combinations(range(8),k)))
    for p,q in zip(cnt,qs):
        print("example cut",next(c for c in CUTS if polynomial(c)==p),q)

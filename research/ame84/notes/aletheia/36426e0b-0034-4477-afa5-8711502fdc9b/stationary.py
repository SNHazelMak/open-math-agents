"""Verify exact KKT class masses as identities over Q[u]/(4u²(u+1)²-3)."""
from model import *
import sympy as sp
from functools import lru_cache

def cut_data(c):
    mats=[logical(a,b) for a,b in normalizer(c) if a or b]
    return [np.block([[m.real,-m.imag],[m.imag,m.real]]).astype(int) for m in mats]

@lru_cache(None)
def classes():
    # S=sum (y^t M y) M y; compare its four integer cubic coefficients.
    p=np.r_[V0.real,V0.imag].astype(int)
    q=np.r_[V1.real,V1.imag].astype(int)
    keys=[]
    for c in CUTS:
        U=np.zeros((4,16),dtype=int)
        for m in cut_data(c):
            a,b=m@p,m@q
            h=[p@a,2*(q@a),q@b]
            for i,k in enumerate(h):U[i]+=k*a;U[i+1]+=k*b
        keys.append(tuple(map(int,U.ravel())))
    count=Counter(keys)
    out=[]
    for c,k in zip(CUTS,keys):
        fam=polynomial(c)==(48,0,0,0,0)
        out.append((fam,count[k]))
    assert sorted(count.values())==[3,8,8,8,8]
    return out,keys

def verify():
    u=sp.symbols('u'); h=u*(u+1); mod=4*h*h-3
    N=8*(h+1); p=np.r_[V0.real,V0.imag].astype(int);q=np.r_[V1.real,V1.imag].astype(int)
    cl,keys=classes()
    weights=[(2-2*h if fam else 4*h/3-1)/n for fam,n in cl]
    assert sp.expand(sum(weights)-1)==0
    # Cleared by N^(5/2)/4. All cuts active at the root and their individual numerator is polynomial(c).
    acc=[0]*16
    for c,k,w in zip(CUTS,keys,weights):
        arr=np.array(k).reshape(4,16)
        energy=sum(int(v)*u**i for i,v in enumerate(polynomial(c)))
        for j in range(16):
            sj=sum(int(v)*u**i for i,v in enumerate(arr[:,j]))
            acc[j]+=w*(N*sj-energy*(int(p[j])+u*int(q[j])))
    assert all(sp.rem(a,mod,u)==0 for a in acc)
    print("Exact reduced/full tangent KKT zero; class sizes 8,8,3 (A) and 8,8 (B).")

if __name__=="__main__":
    verify()

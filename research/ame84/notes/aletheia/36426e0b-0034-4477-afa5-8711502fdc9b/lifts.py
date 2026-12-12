"""Find/check a local Clifford lift of a reflection of the coloured configuration."""
from incidence import *
from stabilizer import fwht
from functools import reduce
from operator import xor

def loc(a,b,i):
    sh=2*(7-i)
    return ((a>>sh)&3)+4*((b>>sh)&3)
def pairing(x,y):
    return ((x&3)&(y>>2)).bit_count()%2 ^ ((y&3)&(x>>2)).bit_count()%2
def sp4():
    ret=[]
    v=(1,2,4,8)
    for r in permutations(range(1,16),4):
        if any(pairing(r[i],r[j])!=pairing(v[i],v[j]) for i,j in combinations(range(4),2)):continue
        ret.append([reduce(xor,(r[i] for i in range(4) if j>>i&1),0) for j in range(16)])
    assert len(ret)==720
    return ret
def obs():
    sets={}
    for c in combinations(range(8),4):
        li=[]
        for a,b in normalizer(c):
            if a==b==0:continue
            m=logical(a,b)
            if any([np.vdot(V0,m@V0),2*np.vdot(V0,m@V1).real,np.vdot(V1,m@V1)]):
                li.append(tuple(loc(a,b,i) for i in range(8)))
        sets[c]=li
    return sets
def solve(p):
    sp=sp4();s=obs()
    cons=[(s[c],s[tuple(sorted(p[i] for i in c))]) for c in s]
    allowed=[[m for m in sp if all({m[x[i]] for x in src}=={y[p[i]] for y in dst} for src,dst in cons)] for i in range(8)]
    print("local candidates", [len(t) for t in allowed])
    def rec(maps):
        i=len(maps)
        if i==8:yield maps;return
        for m in allowed[i]:
            cand=maps+[m]
            if all({tuple(cand[k][x[k]] for k in range(i+1)) for x in src}==
                   {tuple(y[p[k]] for k in range(i+1)) for y in dst} for src,dst in cons):
                yield from rec(cand)
    return rec([])

def pauli(z):
    x=z&3;b=z>>2;j=np.arange(4);m=np.zeros((4,4),complex)
    m[j^x,j]=(1j)**((x&b).bit_count())*(1-2*PAR[j&b])
    return m

def clifford(m):
    x,X,z,Z=[pauli(m[j]) for j in (1,2,4,8)]
    # Unnormalized Gaussian-integer Clifford representative.
    P=(np.eye(4)+z)@(np.eye(4)+Z)
    o=next(y for y in P.T if np.linalg.norm(y)>0)
    U=np.column_stack([o,x@o,X@o,X@x@o])
    assert np.array_equal(U.conj().T@U,np.eye(4)*np.vdot(o,o))
    return U

def test(p,maps):
    mats=[clifford(m) for m in maps]
    w0,w1=coeffs(V0),coeffs(V1)
    def run(w):
        return local(w,mats).reshape(SHAPE).transpose(np.argsort(p)).ravel()
    a,b=run(w0),run(w1)
    t=run(encode(vals()));t/=np.linalg.norm(t);s=encode(vals());idx=np.arange(65536)
    A=span([x for x,z,k in GENS if x]); reps=[];done=set()
    for x in idx:
        if int(x) not in done:reps.append(int(x));done.update(x^j for j in A)
    for x in reps:
        v=t[idx^x]
        if np.linalg.norm(abs(v)-abs(s))>1e-5:continue
        f=fwht(s.conj()*v); z=int(abs(f).argmax())
        if abs(f[z])<.99999:continue
        sign=1-2*PAR[idx&z];c=a[idx^x]*sign;d=b[idx^x]*sign
        r=REPS[0]
        assert c[r] or d[r]
        assert np.array_equal(w0*c[r],c*w0[r]) and np.array_equal(w1*d[r],d*w1[r])
        assert np.array_equal(w0*d[r]+w1*c[r],c*w1[r]+d*w0[r])
        print("verified exact lift",p,[tuple(m[i] for i in (1,2,4,8)) for m in maps],hex(x),hex(z));return True
    return False

if __name__=="__main__":
    sets=obs()
    assert all(len(s)==1 or sum(len({q[i] for q in s})==3 for i in c)>=3 for c,s in sets.items())
    assert all({q[i] for s in sets.values() for q in s}==set(range(16)) for i in range(8))
    maps=list(solve(tuple(range(8))))
    assert maps==[[list(range(16)) for _ in range(8)]]
    for x in range(8):
        for z in range(8):
            if not (x or z):continue
            j=np.arange(8); phases=(1j)**((x&z).bit_count())*(1-2*PAR[j&z])
            assert all(not all(np.array_equal((v*phases)[j^x],sign*v) for v in (V0,V1)) for sign in (-1,1))
    print("Only the 13-generator code stabilizer fixes the ray by on-site Paulis.")
    p=(0,3,2,1,6,7,4,5)
    for i,m in enumerate(solve(p)):
        if test(p,m):break
    else:raise AssertionError("no verified local Clifford lift")

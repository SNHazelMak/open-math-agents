"""Arb-to-integer, independently checkable full-sphere second-order certificate.

The floating eigensolver only proposes a basis: final congruences, dominance, and
error guards are integer comparisons. No SDP, optimization, or solvers of matrix
inequalities are used.
"""
from curvature import section, label, pairing, realify, SYM
from stationary import classes, verify
from model import *
from flint import arb, ctx

Q=2**20
I=np.eye(16,dtype=np.int64)
ctx.prec=100
def fixed(x):
    a=arb(x)*Q
    j=round(float(a))
    assert abs(a-j)<1 and abs(j)<2**39
    return j

def fixedmat(m):
    return np.array([[fixed(x) for x in row] for row in m],dtype=np.int64)

def ri(v):
    return np.r_[v.real,v.imag].astype(np.int64)

def mv(m,v):
    # Exact signed permutations only.
    j=np.abs(m).argmax(1)
    assert np.all(np.abs(m).sum(1)==1)
    return v[j]*m[np.arange(len(j)),j].astype(object)

def certificate():
    verify()
    u=((1+2*arb(3).sqrt()).sqrt()-1)/2
    h=u*(u+1); N=8*(1+h)
    v=np.array([(int(a)+u*int(b))/N.sqrt() for a,b in zip(ri(V0),ri(V1))],dtype=object)
    tables={}
    cls,_=classes()
    for key in [(False,3),(False,8),(True,8),None]:
        wt=arb(1)/8 if key is None else (2-2*h if key[0] else 4*h/3-1)/key[1]
        assert wt>0
        tb=[]
        for im in range(2):
            for z in range(8):
                for x in range(8):
                    m=np.zeros((8,8),complex);j=np.arange(8)
                    m[j^x,j]=1j**((x&z).bit_count()+im)*(1-2*PAR[j&z])
                    vec=mv(realify(m).astype(np.int64),v)
                    tb.append(fixedmat(np.outer(vec,vec)*(8*wt)))
        tables[key]=np.array(tb)

    e=section(range(32)); assert (e>=0).all()
    a,b=e&65535,e>>16
    A=np.zeros((8192,16,16),dtype=np.int64); terms=0
    for c,key in zip(CUTS,cls):
        wt=(2-2*h if key[0] else 4*h/3-1)/key[1]
        bits=[2*(7-i)+k for i in c for k in range(2)]
        p=section(bits+[i+16 for i in bits])
        assert (p>=0).all()    # Each cut realizes every syndrome.
        pa,pb=p&65535,p>>16
        g=np.array([arb(0) for _ in range(16)])
        for x,z in normalizer(c):
            if x or z:
                m=realify(logical(x,z)).astype(np.int64)
                mv_=mv(m,v); ex=sum(v*mv_)
                sign=(1-2*pairing(a,b,x,z)).astype(np.int64)
                A+=(fixed(4*wt*ex)*sign)[:,None,None]*m
                A-=fixed(4*wt*ex*ex)*I
                g+=4*ex*(mv_-ex*v)
                terms+=2
            k=label(a^pa^x,b^pb^z)+64*pairing(a,b,pa^x,pb^z)
            A+=tables[key][k];terms+=1
        # On the common kernel of the 35 first derivatives this term is zero.
        A[0]+=fixedmat(np.outer(g,g));terms+=1

    # Add squared projections on the normal (radial), phase and LU orbit velocities.
    unit=tables[None]; A[0]+=unit[0]+unit[64];terms+=2
    for i in range(8):
        base=2*(7-i)
        for x0 in range(4):
            for z0 in range(4):
                if not x0 and not z0:continue
                x,z=x0<<base,z0<<base
                j=sum(int(pairing(x,z,t,r))<<i for i,(t,r,_) in enumerate(GENS))
                k=label(np.array([a[j]^x]),np.array([b[j]^z]))[0]
                im=1^int(pairing(a[j],b[j],x,z))
                A[j]+=unit[k+64*im];terms+=1
    assert terms*2**39<2**62 and np.array_equal(A,A.transpose(0,2,1))
    # Every rounded summand incurs <1 unit per entry. Symmetric 16x16
    # operator-norm error is <= 16 * terms. Try to certify an extra 1/8.
    D=A-(16*terms+Q//8)*I
    _,vec=np.linalg.eigh(D.astype(float))
    R=np.rint(1024*vec).astype(np.int64)
    # Max absolute intermediate/final entry and row sum fit signed int64.
    assert 16**3*int(abs(R).max())**2*int(abs(D).max())<2**63-1
    S=R.transpose(0,2,1)@D@R
    margin=2*np.diagonal(S,axis1=1,axis2=2)-abs(S).sum(2)
    print("blocks",len(A),"rounding summands",terms,"row-error budget",16*terms,"scale",Q,
          "minimum exact diagonal-dominance margin",margin.min())
    assert np.min(margin)>0
    print("Rigorous: augmented Hessian > (1/8) I, hence positive on the critical normal slice.")

if __name__=="__main__":
    certificate()

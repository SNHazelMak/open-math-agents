"""All 8192 real 16-by-16 syndrome blocks of one full-sphere KKT Hessian."""
from local_test import *

I = np.eye(16)
SYM = np.arange(8192)
def pairing(a,b,x,z):
    return PAR[a&z]^PAR[b&x]

def section(bits):
    """Linear section syndrome -> physical Pauli supported on bits, or -1."""
    piv={}
    for k in bits:
        p=1<<k; a,b=p&65535,p>>16
        h=sum(int(pairing(a,b,x,z))<<j for j,(x,z,_) in enumerate(GENS))
        while h:
            i=h.bit_length()-1
            if i not in piv:
                piv[i]=(h,p);break
            v,q=piv[i];h^=v;p^=q
    c=np.full(8192,-1,dtype=np.int64);c[0]=0
    for h,p in piv.values():
        j=np.flatnonzero(c>=0);c[j^h]=c[j]^p
    j=np.flatnonzero(c>=0);a=c[j]&65535;b=c[j]>>16
    assert np.array_equal(sum(pairing(a,b,t,r).astype(np.int64)<<k for k,(t,r,_) in enumerate(GENS)),j)
    return c

def realify(a):
    return np.block([[a.real,-a.imag],[a.imag,a.real]])

def setup():
    v=vals()
    B=[]
    idx=np.arange(8);par=PAR[:8]
    for im in range(2):
        for z in range(8):
            for x in range(8):
                w=(1j**((x&z).bit_count()+im)) * (((-1.)**par[idx&z])*v)[idx^x]
                wr=np.r_[w.real,w.imag]
                B.append(8*np.outer(wr,wr))
    e=section(range(32)); assert (e>=0).all()
    return e,np.array(B)

def label(a,b):
    r0=REPS[0]
    x=CLS[r0^a].astype(np.int64)
    assert (x>=0).all()
    z=np.zeros_like(x)
    for k in (1,2,4):
        r=REPS[k]
        dp=(2*PAR[(r^r0)&b] + PH[r0^a]-PH[r^a])%4
        assert not np.any(dp%2)
        z|=k*(dp//2)
    for j,r in enumerate(REPS):
        assert np.all(CLS[r^a]==(x^j))
        assert np.all((2*PAR[(r^r0)&b]+PH[r0^a]-PH[r^a])%4==2*PAR[z&j])
    return x+8*z

def block(c,e,B,ids):
    v=vals();e=e[ids];a=e&65535;b=e>>16
    bits=[2*(7-i)+k for i in c for k in range(2)]
    p=section(bits+[i+16 for i in bits])[ids]; valid=p>=0
    ix=np.nonzero(valid)[0]; pa=(p&65535)[ix]; pb=(p>>16)[ix]
    H=np.zeros((len(a),16,16))
    for x,z in normalizer(c):
        if x or z:
            m=logical(x,z); coef=np.vdot(v,m@v).real
            if abs(coef)>1e-14:
                sign=1-2*pairing(a,b,x,z)
                H+=4*coef*sign[:,None,None]*realify(m)
                H-=4*(coef**2)*I
        # Identity belongs to f+1, not f; its transition vanishes on the tangent.
        l=label(a[ix]^pa^x,b[ix]^pb^z)
        im=pairing(a[ix],b[ix],pa^x,pb^z)
        H[ix]+=B[l+64*im]
    return H

def curvature():
    s=encode(vals());g,q=gradients(s)
    w=weights(g); rr=repeated(g)
    for r in rr: w[r]=np.mean(w[r])
    print("class totals", [w[r].sum() for r in rr], "KKT norm",np.linalg.norm(w@g))
    e,B=setup();H=np.zeros((8192,16,16))
    for c,wc in zip(CUTS,w): H+=wc*block(c,e,B,SYM)
    # On trivial syndrome restrict to complex-projective critical tangent; elsewhere automatically critical.
    W=np.array([encode(x) for x in np.eye(8)])
    G=g@W.conj().T
    z=np.vstack([np.c_[G.real,G.imag], np.r_[vals().real,vals().imag],np.r_[-vals().imag,vals().real]])
    K=null_space(z,rcond=1e-9)
    print("trivial syndrome projected eigs", np.linalg.eigvalsh(K.T@H[0]@K))
    E,V=np.linalg.eigh(H[1:]);m=E[:,0]
    print("nontrivial spectrum range",E.min(),E.max(),"negative modes",np.sum(E< -1e-8),"negative sectors",np.sum(m< -1e-8),"null",np.sum(abs(E)<1e-8))
    print("smallest distinct sector minima",np.unique(m.round(6))[:20])
    # Scalar cross-check against the direct full-space quartic sphere Hessians.
    for i in [int(np.argmin(m))+1,1,1000,8001]:
        h=V[i-1,:,0];cs=encode(h[:8]+1j*h[8:]);a=int(e[i]&65535);b=int(e[i]>>16)
        v=(1j)**((a&b).bit_count())*((1-2*PAR[np.arange(65536)&b])*cs)[np.arange(65536)^a]
        v=v/np.linalg.norm(v)
        d=sphere2(s,v); bl=np.array([h@block(c,e,B,np.array([i]))[0]@h for c in CUTS])
        print("control",i,"weighted",w@d,"cut min/max",d.min(),d.max(),"direct mismatch",np.max(abs(d-bl)))
        assert np.max(abs(d-bl))<1e-9
    return H,e,B,E,V,w

if __name__=="__main__":
    curvature()

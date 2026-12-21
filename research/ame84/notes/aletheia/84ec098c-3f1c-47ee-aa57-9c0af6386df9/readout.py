"""Readout operators in orbit coordinates (8192 orbit states of V) and induced label maps of symmetries."""
import numpy as np
from sector_ops import form, q
import class0 as c0

o=np.load('orbits.npz'); LAB=o['lab']; FAC=o['fac']
NK=LAB.shape[0]; N=65536
H=np.array([[(-1)**form(x,n) for x in range(16)] for n in range(16)],float)
THETA=c0.prod_pairs(np.array([(-1)**q(t) for t in range(16)],float)).real
def walsh(v):
    t=v.reshape(16,16,16,16)
    for ax in range(4):
        t=np.moveaxis(np.tensordot(H,t,axes=([1],[ax])),0,ax)
    return t.reshape(-1)
def spread(P,phase=None):
    """orbit vector -> tau vector; p_tau = P_k/4 (phase pattern optional)"""
    v=np.zeros(N,dtype=complex if phase is not None else float)
    if phase is None:
        v[LAB.reshape(-1)]=np.repeat(P,4)/4
    else:
        v[LAB.reshape(-1)]=(P[:,None]*phase/4).reshape(-1)
    return v
U_PHASE=FAC**2   # u_tau = Z_k * c_{k,i}^2 / 4
def readL(P): return walsh(spread(P))                 # r_L up to sign (-1)^{q(x)}
def readG(P): return walsh(THETA*spread(P))           # r_G up to unimodular c(x) and global sign
def readBG(Z): return walsh(spread(Z,U_PHASE))        # t_G up to unimodular factor
def readBL(Z): return walsh(THETA*spread(Z,U_PHASE))  # t_L up to unimodular factor

def label_map(read,perm,phase_fn=None,rng=None):
    """Find x -> x' with |read(P o perm^{-1})(x')| = |read(P)(x)| structurally (hash matching).
    perm: orbit permutation k -> perm[k]. Returns array lm with lm[x]=x' or -1 if x is identically zero."""
    rng=rng or np.random.default_rng(0)
    inv=np.argsort(perm)
    r1=rng.normal(size=NK); r2=rng.normal(size=NK)
    if phase_fn is not None:
        r1=r1+1j*rng.normal(size=NK); r2=r2+1j*rng.normal(size=NK)
    h=read(r1)+1e-3*read(r2)
    # moved state: P'[perm[k]] = P[k] (times phase for U)
    def moved(r):
        out=np.zeros_like(r); out[perm]=r if phase_fn is None else phase_fn(r)
        return out
    hp=read(moved(r1))+1e-3*read(moved(r2))
    key=lambda v: np.round(np.abs(v),9)
    k0=key(h); k1=key(hp)
    lm=np.full(N,-1)
    zero=k0<1e-9
    order=np.argsort(k1); sk=k1[order]
    pos=np.searchsorted(sk,k0)
    ok=(pos<N)&(np.abs(sk[np.minimum(pos,N-1)]-k0)<1e-8)
    lm[ok&~zero]=order[pos[ok&~zero]]
    return lm,zero

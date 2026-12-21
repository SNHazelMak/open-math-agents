"""Explicit-operator model of the twisted sector (cycle-position order A0..A3,B0..B3).
Exploration helper: checks conventions against b6f17083/verify.py (turn, signs)."""
import numpy as np
from itertools import product

def bit(a,i): return (a>>i)&1
def q(a): return ((a&(a>>2))&3).bit_count()&1
def form(a,b): return (((a&(b>>2))&3).bit_count()+(((a>>2)&b)&3).bit_count())&1

def local_pauli(lab):
    xh,xl,zh,zl = bit(lab,0),bit(lab,1),bit(lab,2),bit(lab,3)
    M=np.zeros((4,4),complex)
    for k in range(4):
        h,l=k>>1,k&1
        k2=((h^xh)<<1)|(l^xl)
        # X^x Z^z |k> = (-1)^{z.k} X^x|k>
        M[k2,k]=(-1)**(zh*h+zl*l)
    ph=1j**(((lab&(lab>>2))&3).bit_count())
    return ph*M
P=[local_pauli(l) for l in range(16)]
for l in range(16):
    assert np.allclose(P[l],P[l].conj().T)
    assert np.allclose(P[l].T, (-1)**q(l)*P[l])
assert np.allclose(P[4],np.diag([1,1,-1,-1]))
Dm=P[4]

def apply_local(psi,M,site):
    t=np.moveaxis(psi,site,0)
    t=np.tensordot(M,t,axes=([1],[0]))
    return np.moveaxis(t,0,site)

def apply_T(psi):
    # content at cycle position i moves to i+1; then D at position 0 of each cycle
    out=psi.copy()
    out=np.moveaxis(out,[0,1,2,3],[1,2,3,0])
    out=np.moveaxis(out,[4,5,6,7],[5,6,7,4])
    out=apply_local(out,Dm,0); out=apply_local(out,Dm,4)
    return out

def apply_pauli(psi,w):
    for s,l in enumerate(w):
        if l: psi=apply_local(psi,P[l],s)
    return psi

def turn(w):
    return (w[3],*w[:3],w[7],*w[4:7]), (w[3]^w[7])&1

if __name__=='__main__':
    rng=np.random.default_rng(1)
    psi=rng.normal(size=(4,)*8)+1j*rng.normal(size=(4,)*8)
    for _ in range(20):
        w=tuple(rng.integers(0,16,8))
        tw,e=turn(w)
        lhs=apply_T(apply_pauli(psi,w))
        rhs=(-1)**e*apply_pauli(apply_T(psi),tw)
        assert np.allclose(lhs,rhs)
    # T^4 = P_g
    t=psi
    for _ in range(4): t=apply_T(t)
    assert np.allclose(t,apply_pauli(psi,(4,)*8))
    print('conventions OK: T P_w T^-1 = (-1)^e P_turn(w), T^4 = P_g')

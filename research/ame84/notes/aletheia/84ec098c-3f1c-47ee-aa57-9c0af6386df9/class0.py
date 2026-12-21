"""Class-pair-0 (L2 u Gvec) readouts in the pair-Bell basis; float checks against explicit states."""
import numpy as np
from itertools import product
from sector_ops import P, q, form, apply_T, apply_pauli, Dm
import pairbell as pb

N=pb.N
B=pb.Bmat  # rows beta_t (flattened 4x4)
def act_pair(M):
    """16x16 matrix of operator M (on pair a,b; 16x16 in |ja,kb>) in Bell basis: <beta_s|M|beta_t>."""
    return B.conj()@M@B.T
SW=np.zeros((16,16))
for j,k in product(range(4),repeat=2): SW[k*4+j,j*4+k]=1
S=np.kron(Dm,np.eye(4))@SW
Sb=act_pair(S)
s_ph=np.array([Sb[t^4,t] for t in range(16)]); assert np.allclose(abs(s_ph),1)
chi=np.zeros((16,16)); phiG=np.zeros((16,16),complex)
for x in range(16):
    ML=act_pair(np.kron(P[x],P[x])); MG=act_pair(np.kron(P[x^4],P[x]))
    for t in range(16):
        assert abs(abs(ML[t,t])-1)<1e-9; chi[x,t]=ML[t,t].real
        assert abs(abs(MG[t^4,t])-1)<1e-9; phiG[x,t]=MG[t^4,t]
theta=np.array([(-1)**q(t) for t in range(16)])
# product helpers over the 4 pairs (labels ordered as PAIRS, tau index = ravel of 4 digits)
idx=np.array(list(product(range(16),repeat=4)))
def prod_pairs(f):  # f: 16-vector per pair -> N-vector
    return np.prod(f[idx],axis=1)
kappa=-prod_pairs(s_ph)            # psi[tau^delta] = kappa[tau] psi[tau]
thetaN=prod_pairs(theta.astype(complex))
dmask=np.ravel_multi_index((idx^4).T,(16,)*4)  # tau -> tau^delta

def transform(v,K):
    """apply per-pair 16x16 matrix K (rows = output label x, cols = tau) on all four pairs."""
    t=v.reshape(16,16,16,16).astype(complex)
    for ax in range(4):
        t=np.moveaxis(np.tensordot(K,t,axes=([1],[ax])),0,ax)
    return t.reshape(-1)

def readouts(psi_tau):
    p=abs(psi_tau)**2; u=psi_tau**2
    rL=transform(p,chi)
    rG=transform(np.conj(psi_tau[dmask])*psi_tau,phiG)
    tL=transform(thetaN*u,chi)
    tG=transform(thetaN[dmask]*psi_tau[dmask]*psi_tau,phiG)
    return rL,rG,tL,tG

if __name__=='__main__':
    img,ph=pb.T_monomial(); orbs=pb.sector_orbits(img,ph)
    rng=np.random.default_rng(11)
    v=pb.random_sector_state(rng,orbs); psi=pb.from_bell(v)
    assert np.allclose(v[dmask],kappa*v); print('kappa relation psi[tau^delta]=kappa psi[tau]: OK')
    rL,rG,tL,tG=readouts(v)
    assert np.allclose(rG,transform(np.conj(kappa)*abs(v)**2,phiG))
    assert np.allclose(tG,transform(thetaN[dmask]*kappa*v**2,phiG))
    ok=0
    for _ in range(25):
        xs=rng.integers(0,16,4)
        wl=[0]*8; wg=[0]*8
        for j,(a,b) in enumerate(pb.PAIRS):
            wl[a]=wl[b]=xs[j]; wg[a]=xs[j]^4; wg[b]=xs[j]
        k=np.ravel_multi_index(xs,(16,)*4)
        for w,r,t in ((wl,rL[k],tL[k]),(wg,rG[k],tG[k])):
            Pp=apply_pauli(psi,tuple(w))
            rr=np.vdot(psi,Pp); tt=np.sum(psi*Pp)
            assert abs(rr-r)<1e-10 and abs(tt-t)<1e-10, (rr,r,tt,t); ok+=1
    print('readout formulas r_L,r_G,t_L,t_G verified on',ok,'random labels')
    print('rG real?',np.allclose(rG.imag,0),' tL,tG complex ok')

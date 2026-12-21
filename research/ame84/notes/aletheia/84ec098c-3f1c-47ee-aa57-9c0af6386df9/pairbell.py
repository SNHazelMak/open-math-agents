"""Pair-Bell description of the twisted sector V = ker(T + iI).

Opposite pairs (cycle positions) (A0,A2),(B0,B2),(A1,A3),(B1,B3); on each pair use the Bell basis
beta_t = (P_t (x) I)|Omega>/2 (t = 0..15, P_t on the first site of the pair).
Everything here is float/complex *discovery and checking* code; exact statements are re-derived
in exact arithmetic in cert_*.py.
"""
import numpy as np
from itertools import product
from sector_ops import P, q, form, apply_T, apply_pauli, Dm

PAIRS=[(0,2),(4,6),(1,3),(5,7)]
N=16**4
Bmat=np.array([(P[t]/2).reshape(-1) for t in range(16)])

def bell_amps(psi):
    t=np.transpose(psi,[a for pr in PAIRS for a in pr]).reshape(16,16,16,16)
    for ax in range(4):
        t=np.moveaxis(np.tensordot(Bmat.conj(),t,axes=([1],[ax])),0,ax)
    return t.reshape(-1)

def from_bell(v):
    t=v.reshape(16,16,16,16)
    for ax in range(4):
        t=np.moveaxis(np.tensordot(Bmat.T,t,axes=([1],[ax])),0,ax)
    order=[a for pr in PAIRS for a in pr]
    return np.transpose(t.reshape((4,)*8),np.argsort(order))

def _T_single(ts):
    v=np.zeros(N,complex); v[np.ravel_multi_index(ts,(16,)*4)]=1
    w=bell_amps(apply_T(from_bell(v)))
    k=np.flatnonzero(abs(w)>1e-9); assert len(k)==1
    return k[0],w[k[0]]

def T_monomial():
    """Return (img, ph): T beta_tau = ph[tau] beta_img[tau] (all 65536 labels, factorised & spot-checked)."""
    bk,bph=_T_single((0,0,0,0)); base=np.unravel_index(bk,(16,)*4)
    tg=[None]*4; lm=[None]*4; pm=[None]*4
    for j in range(4):
        labs=[];phs=[]
        for t in range(16):
            ts=[0]*4; ts[j]=t
            k,ph=_T_single(tuple(ts)); labs.append(np.unravel_index(k,(16,)*4)); phs.append(ph/bph)
        tgt=[i for i in range(4) if any(l[i]!=base[i] for l in labs)]
        tg[j]=tgt[0] if tgt else [i for i in range(4)][0]
        if not tgt:  # label map trivial on this pair? find by base
            raise RuntimeError
        lm[j]=np.array([l[tg[j]] for l in labs]); pm[j]=np.array(phs)
    idx=np.array(list(product(range(16),repeat=4)))
    img=np.zeros((N,4),int); ph=np.full(N,bph,complex)
    for j in range(4):
        img[:,tg[j]]=lm[j][idx[:,j]]; ph*=pm[j][idx[:,j]]
    imgk=np.ravel_multi_index(img.T,(16,)*4)
    rng=np.random.default_rng(5)
    for k in rng.integers(0,N,60):
        kk,p2=_T_single(tuple(idx[k])); assert kk==imgk[k] and abs(p2-ph[k])<1e-9
    return imgk,ph

def sector_orbits(img,ph,mu=-1j):
    """Orbits of T on labels; amplitude relation psi[img[t]] = (ph[t]/mu) psi[t].
    Returns list of (orbit labels, relative factors c with psi[orbit[i]] = c[i] psi[orbit[0]]) for consistent orbits."""
    seen=np.zeros(N,bool); orbs=[]
    for s in range(N):
        if seen[s]: continue
        lab=[s]; fac=[1+0j]
        t=s
        while True:
            f=fac[-1]*ph[t]/mu; t=img[t]
            if t==s: break
            lab.append(t); fac.append(f)
        for l in lab: seen[l]=True
        ok=abs(f-1)<1e-9
        if ok: orbs.append((np.array(lab),np.array(fac)))
    return orbs

def random_sector_state(rng,orbs):
    v=np.zeros(N,complex)
    for lab,fac in orbs:
        z=rng.normal()+1j*rng.normal()
        v[lab]=z*fac
    return v/np.linalg.norm(v)

if __name__=='__main__':
    img,ph=T_monomial()
    orbs=sector_orbits(img,ph)
    sizes=np.bincount([len(o[0]) for o in orbs])
    print('consistent T-orbits on pair-Bell labels:',len(orbs),'size histogram',dict(enumerate(sizes)),
          'dim V =',len(orbs))
    rng=np.random.default_rng(7)
    v=random_sector_state(rng,orbs); psi=from_bell(v)
    assert np.allclose(apply_T(psi),-1j*psi); print('random pair-Bell sector vector is a -i eigenvector of T: OK')

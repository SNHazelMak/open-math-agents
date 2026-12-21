"""Phases of the symmetry generators on orbit states (needed for the Bell/U block); checks b-table invariance."""
import numpy as np
import symmetries as sy, readout as ro
from sector_ops import q
import class0 as c0
LAB=ro.LAB; FAC=ro.FAC; NK=ro.NK
THETA_tau=c0.prod_pairs(np.array([(-1)**q(t) for t in range(16)],float)).real
where=np.full(ro.N,-1); where[LAB.reshape(-1)]=np.repeat(np.arange(NK),4)
pos=np.full(ro.N,-1); pos[LAB.reshape(-1)]=np.tile(np.arange(4),NK)
def orbit_action(imgk,ph,anti=False):
    tgt=where[imgk[LAB]]; assert np.all(tgt==tgt[:,:1]); m=tgt[:,0]
    j=pos[imgk[LAB]]
    coef=FAC*ph[LAB]
    if anti: coef=np.conj(coef)*THETA_tau[imgk[LAB]]
    phi=coef/FAC[m[:,None],j]
    assert np.allclose(phi,phi[:,:1]), 'orbit state not mapped to a multiple of an orbit state'
    return m,phi[:,0]
if __name__=='__main__':
    ops=sy.generators(); out={}
    w=np.load('witness_class0_float.npz')
    for nm,op in ops.items():
        imgk,ph=sy.monomial(op)
        anti=(nm=='reflect')
        m,phi=orbit_action(imgk,ph,anti)
        out[nm+'_perm']=m; out[nm+'_phi']=phi; out[nm+'_anti']=np.array(anti)
        for fam,read,tab in (('BG',ro.readBG,w['bG']),('BL',ro.readBL,w['bL'])):
            pf=(lambda r,phi=phi,anti=anti: phi**2*(np.conj(r) if anti else r))
            lm,zero=ro.label_map(read,m,pf)
            nz=~zero; okm=nz&(lm>=0)
            inv=np.all(np.abs(tab[okm]-tab[lm[okm]])<1e-15)
            print(nm,fam,'unmatched',int(np.sum(nz&(lm<0))),'witness invariant',inv,'zeros ok',bool(np.all(tab[zero]==0)),flush=True)
    np.savez_compressed('orbit_actions.npz',**out)

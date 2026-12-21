"""Positive control of the Gamma-invariant class-0 relaxation: the symmetrised moments of a genuine
sector vector satisfy every constraint (readouts, PSD blocks, DNN, |U|<=V, diag U = diag V)."""
import numpy as np, pickle, time
import invariant as inv, readout as ro
NK=8192
def genuine_orbital_moments(O,z):
    P=np.abs(z)**2; Z=z**2
    size,_=O.sizes()
    sv=np.zeros(O.n); sa=np.zeros(O.n); sb=np.zeros(O.n)
    for i in range(0,NK,256):
        K=np.repeat(np.arange(i,i+256),NK); M=np.tile(np.arange(NK),256)
        ids,sg,fl=O.lookup(K,M)
        Vkm=P[K]*P[M]; Ukm=Z[K]*np.conj(Z[M])
        u=sg*Ukm; u=np.where(fl,np.conj(u),u)   # kap(sigma U) = u
        sv+=np.bincount(ids,weights=Vkm,minlength=O.n)
        sa+=np.bincount(ids,weights=u.real,minlength=O.n); sb+=np.bincount(ids,weights=u.imag,minlength=O.n)
    T=np.array(O.otype)
    sa*= (T=='C')|(T=='R'); sb*=(T=='C')|(T=='I')
    return sv/size,sa/size,sb/size
def tables(z):
    P=np.abs(z)**2; Z=z**2
    return {'L':ro.readL(P)**2,'G':ro.readG(P)**2,'BG':np.abs(ro.readBG(Z))**2,'BL':np.abs(ro.readBL(Z))**2}
if __name__=='__main__':
    t0=time.time(); O=inv.Orbitals()
    B=pickle.load(open('blocks.pkl','rb')); RC=pickle.load(open('readout_coeffs.pkl','rb')); C=np.load('label_classes.npz')
    rng=np.random.default_rng(5); z=rng.normal(size=NK)+1j*rng.normal(size=NK); z/=np.linalg.norm(z)
    v,a,b=genuine_orbital_moments(O,z); print('moments',time.time()-t0,flush=True)
    tab=tables(z)
    for kind,var in (('L',v),('G',v),('BG',a),('BL',a)):
        ids,coef=RC[kind]; lhs=coef@var
        rhs=np.array([tab[kind][C[kind]==c].sum() for c in ids])
        print(kind,'readout max rel err',np.max(np.abs(lhs-rhs))/np.max(np.abs(rhs)))
    print('DNN min',v.min(),' |u|<=v violation',np.max(np.hypot(a,b)-v))
    minV=min(np.linalg.eigvalsh(((B['BV'][B['offV'][j]:B['offV'][j]+len(bb)**2]@v).reshape(len(bb),len(bb)))).min()
             for j,bb in B['blocksV'].items() if len(bb))
    minU=min(np.linalg.eigvalsh(((B['BUr'][B['offU'][j]:B['offU'][j]+len(bb)**2]@a)+1j*(B['BUi'][B['offU'][j]:B['offU'][j]+len(bb)**2]@b)).reshape(len(bb),len(bb))).min()
             for j,bb in B['blocksU'].items() if len(bb))
    print('min block eigenvalues V,U',minV,minU,'time',time.time()-t0)

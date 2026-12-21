import numpy as np
import readout as ro
P=np.load('orbit_perms.npz')
w=np.load('witness_class0_float.npz')
for nm in P.files:
    for fam,read,tab in (('L',ro.readL,w['aL']),('G',ro.readG,w['aG'])):
        lm,zero=ro.label_map(read,P[nm])
        nz=~zero
        bad=np.sum(lm[nz]<0)
        inj=len(np.unique(lm[nz&(lm>=0)]))==np.sum(nz&(lm>=0))
        inv=np.all(np.abs(tab[nz&(lm>=0)]-tab[lm[nz&(lm>=0)]])<1e-15)
        zero_ok=np.all(tab[zero]==0)
        print(nm,fam,'unmatched',bad,'injective',inj,'witness invariant',inv,'structural zeros',int(zero.sum()),'witness zero there',zero_ok)

"""Readout coefficients (per class, per orbital) for the Gamma-invariant class-0 relaxation."""
import numpy as np, pickle, time
import invariant as inv, readout as ro
NK=8192
def class_coeffs(O,comp,kind):
    """coef[c,O] with sum_{x in class c} table(x) = sum_O coef[c,O]*var_O (v for 'L','G'; Re u for 'BG','BL')."""
    LAB=ro.LAB; TH=ro.THETA[LAB]; PH=ro.U_PHASE.real if np.iscomplexobj(ro.U_PHASE) else ro.U_PHASE
    PH=np.real(PH)
    wl={'L':np.ones((NK,4)),'G':TH,'BG':PH,'BL':TH*PH}[kind]
    size,_=O.sizes()
    r=np.array([a for a,_ in O.orep]); l=np.array([b for _,b in O.orep])
    ids=np.unique(comp[comp>=0])
    coef=np.zeros((len(ids),O.n))
    for ci,c in enumerate(ids):
        zh=ro.walsh((comp==c).astype(float))
        acc=np.zeros(O.n)
        for i in range(4):
            for j in range(4):
                acc+=wl[r,i]*wl[l,j]*zh[LAB[r,i]^LAB[l,j]]
        coef[ci]=size*acc/16
    return ids,coef
if __name__=='__main__':
    t0=time.time(); O=inv.Orbitals(); C=np.load('label_classes.npz')
    out={}
    for kind in ('L','G','BG','BL'):
        ids,coef=class_coeffs(O,C[kind],kind); out[kind]=(ids,coef)
        print(kind,coef.shape,time.time()-t0,flush=True)
    pickle.dump(out,open('readout_coeffs.pkl','wb'))

"""Facial-reduction probe: kernels forced by the witness zero patterns on V (ordinary) and U (Bell) blocks."""
import numpy as np, time
import readout as ro
t0=time.time()
w=np.load('witness_class0_float.npz')
LAB=ro.LAB; TH=ro.THETA; PH=ro.U_PHASE
def zhat(mask): return ro.walsh(mask.astype(float))
def gram(z_list):
    G=np.zeros((ro.NK,ro.NK),complex)
    for zh,ph_left,ph_right in z_list:
        for i in range(4):
            for j in range(4):
                X=np.bitwise_xor.outer(LAB[:,i],LAB[:,j])
                G+=np.outer(np.conj(ph_left[:,i]),ph_right[:,j])*zh[X]
    return G/16
ones=np.ones((ro.NK,4)); thl=TH[LAB]
GV=gram([(zhat(w['aL']==0),ones,ones),(zhat(w['aG']==0),thl,thl)]).real
GU=gram([(zhat(w['bG']==0),PH,PH),(zhat(w['bL']==0),thl*PH,thl*PH)])
print('grams',time.time()-t0,flush=True)
def kernel(G,tol=1e-7):
    ev,V=np.linalg.eigh(G)
    k=np.sum(ev<tol*max(1,ev.max()))
    return V[:,:k],ev
BV,evV=kernel(GV); BU,evU=kernel(GU)
print('dim K_V',BV.shape[1],'dim K_U',BU.shape[1],flush=True)
rv=np.linalg.norm(BV,axis=1); ru=np.linalg.norm(BU,axis=1)
print('dead coords V',np.sum(rv<1e-6),' dead coords U',np.sum(ru<1e-6))
np.savez_compressed('kernels.npz',BV=BV,BU=BU)
print('time',time.time()-t0)

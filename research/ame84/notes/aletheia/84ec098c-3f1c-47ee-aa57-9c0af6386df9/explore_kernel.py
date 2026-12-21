import numpy as np, time
from sector_ops import form
import class0 as c0
t0=time.time()
o=np.load('orbits.npz'); lab=o['lab']
w=np.load('witness_class0_float.npz')
ZL=(w['aL']==0); ZG=(w['aG']==0)
H=np.array([[(-1)**form(x,n) for x in range(16)] for n in range(16)],float)
def walsh(v):
    t=v.reshape(16,16,16,16).astype(float)
    for ax in range(4):
        t=np.moveaxis(np.tensordot(H,t,axes=([1],[ax])),0,ax)
    return t.reshape(-1)
zL=walsh(ZL.astype(float)); zG=walsh(ZG.astype(float))
# e_tau = d(tau) conj(kappa_tau) on support (real +-1)
dprod=c0.prod_pairs(np.array([1,1j,1,1j,1,-1j,1,-1j,1,1j,1,1j,1,-1j,1,-1j]))
e=dprod*np.conj(c0.kappa)
sup=lab.reshape(-1)
assert np.allclose(e[sup].imag,0); e=e.real
GL=np.zeros((8192,8192)); GG=np.zeros((8192,8192))
for i in range(4):
    for j in range(4):
        X=np.bitwise_xor.outer(lab[:,i],lab[:,j])
        GL+=zL[X]
        GG+=np.outer(e[lab[:,i]],e[lab[:,j]])*zG[X]
GL/=16; GG/=16
print('gram built',time.time()-t0,flush=True)
ev=np.linalg.eigvalsh(GL+GG)
print('smallest eigenvalues',ev[:12]); print('count < 1e-8:',np.sum(ev<1e-8),' next',ev[np.sum(ev<1e-8):np.sum(ev<1e-8)+5])
evL=np.linalg.eigvalsh(GL); print('L-only kernel dim',np.sum(evL<1e-8))
print('time',time.time()-t0)

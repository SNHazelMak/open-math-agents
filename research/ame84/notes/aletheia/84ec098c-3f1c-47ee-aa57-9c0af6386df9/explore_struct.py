import numpy as np, time
import class0 as c0, pairbell as pb
from sector_ops import q, form
# check chi = (-1)^{[x,t]+q(x)} and phiG = c(x) (-1)^{[x,t]} d(t)
for x in range(16):
    for t in range(16):
        assert c0.chi[x,t]==(-1)**(form(x,t)+q(x))
dG=c0.phiG[0].copy()
cx=np.array([c0.phiG[x,0]/dG[0] for x in range(16)])
for x in range(16):
    for t in range(16):
        assert abs(c0.phiG[x,t]-cx[x]*(-1)**form(x,t)*dG[t])<1e-12
print('phiG factorises: c(x)=',np.round(cx,3),' d(t)=',np.round(dG,3))
img,ph=pb.T_monomial(); orbs=pb.sector_orbits(img,ph)
lab=np.array([o[0] for o in orbs]); fac=np.array([o[1] for o in orbs])
np.savez_compressed('orbits.npz',lab=lab,fac=fac,img=img,ph=ph)
print('saved orbits', lab.shape)

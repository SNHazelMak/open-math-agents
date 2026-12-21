import numpy as np
from sector_ops import form, q
import class0 as c0
w=np.load('witness_class0_float.npz')
H=np.array([[(-1)**form(x,n) for x in range(16)] for n in range(16)],float)
def iwalsh(v):
    t=v.reshape(16,16,16,16).astype(float)
    for ax in range(4):
        t=np.moveaxis(np.tensordot(H,t,axes=([1],[ax])),0,ax)
    return t.reshape(-1)/65536
A=iwalsh(w['aL']); AG=iwalsh(w['aG']); BL=iwalsh(w['bL']); BG=iwalsh(w['bG'])
print('min A',A.min(),' min A-|AG|',(A-abs(AG)).min(),' min A-|BL|',(A-abs(BL)).min(),' min A-|BG|',(A-abs(BG)).min())
# per-pair kernels: f for b_G
theta=np.array([(-1)**q(t) for t in range(16)])
s=np.array([c0.Sb[t^4,t] for t in range(16)])
d=np.array([1,1j,1,1j,1,-1j,1,-1j,1,1j,1,1j,1,-1j,1,-1j])
f=theta[np.arange(16)^4]*(-s)*d
print('f per pair',np.round(f,3))
e=theta
# check whether f*conj(f(t+n)) relates to a linear character in t for each n (per pair)
for n in range(16):
    r=f*np.conj(f[np.arange(16)^n]); g=e*e[np.arange(16)^n]
    print(n, np.round(r,2).tolist(), g.tolist())

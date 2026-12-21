import numpy as np
from scipy.optimize import linprog
import readout as ro, bm_diag as bd
w=np.load('witness_class0_float.npz')
KO=bd.KO; NO=KO.max()+1; sizes=np.bincount(KO)
H=np.vstack([np.stack([ro.readL((KO==j).astype(float)) for j in range(NO)],axis=1),
             np.stack([ro.readG((KO==j).astype(float)) for j in range(NO)],axis=1)])
s=np.sqrt(np.concatenate([w['aL'],w['aG']]))
lab=np.arange(len(s))
# canonical sign + dedupe
nz=np.any(np.abs(H)>1e-12,axis=1)
Hn=H[nz]; sn=s[nz]; ln=lab[nz]
first=np.argmax(np.abs(Hn)>1e-12,axis=1); sg=np.sign(Hn[np.arange(len(Hn)),first]); Hc=Hn*sg[:,None]
key=np.round(np.hstack([Hc,sn[:,None]]),10)
_,idx,inv=np.unique(key,axis=0,return_index=True,return_inverse=True)
Hu=Hc[idx]; su=sn[idx]
print('distinct (row,bound) pairs',len(Hu),' of which zero-bound',np.sum(su==0))
m=len(Hu)
# variables c+ (m), c- (m): min s.(c+ + c-) s.t. (c+ - c-)^T Hu[:,j] <= -sizes[j]
A=np.hstack([Hu.T,-Hu.T]); b=-sizes.astype(float)
res=linprog(np.concatenate([su,su]),A_ub=A,b_ub=b,bounds=[(0,None)]*(2*m),method='highs')
print('Farkas LP status',res.status,'min cost',res.fun)
c=res.x[:m]-res.x[m:]
used=np.flatnonzero(np.abs(c)>1e-12)
print('rows used',len(used),'cost from nonzero-bound rows',np.sum(su[used]*np.abs(c[used])))
for i in used: print(' row',i,'bound s',su[i],'c',c[i], 'label',ln[idx[i]])
np.savez('farkas_sym.npz',Hu=Hu,su=su,c=c,labels=ln[idx],sign=sg[idx])

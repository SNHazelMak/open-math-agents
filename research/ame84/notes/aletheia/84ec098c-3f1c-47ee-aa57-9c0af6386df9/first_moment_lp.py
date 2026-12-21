import numpy as np
from scipy.optimize import linprog
import readout as ro, bm_diag as bd
w=np.load('witness_class0_float.npz')
KO=bd.KO; NO=KO.max()+1
H=np.stack([ro.readL((KO==j).astype(float)) for j in range(NO)],axis=1)   # 65536 x 24
HG=np.stack([ro.readG((KO==j).astype(float)) for j in range(NO)],axis=1)
sizes=np.bincount(KO)
zL=w['aL']==0; zG=w['aG']==0
Aeq=np.vstack([sizes[None,:],H[zL],HG[zG]]); beq=np.concatenate([[1],np.zeros(zL.sum()+zG.sum())])
# drop duplicate rows
Aeq_u,idx=np.unique(np.round(Aeq,12),axis=0,return_index=True); beq_u=beq[idx]
print('equality rows unique',len(Aeq_u),'rank',np.linalg.matrix_rank(Aeq_u))
res=linprog(np.zeros(NO),A_eq=Aeq_u,b_eq=beq_u,bounds=[(0,None)]*NO,method='highs')
print('zero-pattern LP:',res.status,res.message)
if res.status==0:
    f=res.x; print('f',np.round(f*sizes,4))
# add Cauchy-Schwarz bounds
nzL=~zL; nzG=~zG
Aub=np.vstack([H[nzL],-H[nzL],HG[nzG],-HG[nzG]]); bub=np.concatenate([np.sqrt(w['aL'][nzL])]*2+[np.sqrt(w['aG'][nzG])]*2)
res2=linprog(np.zeros(NO),A_ub=Aub,b_ub=bub,A_eq=Aeq_u,b_eq=beq_u,bounds=[(0,None)]*NO,method='highs')
print('with CS bounds:',res2.status,res2.message)

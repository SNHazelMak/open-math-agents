"""Write cert_first_moment.json: weights d'_x for class-0 labels x (family L: Pauli (x_j,x_j) on each opposite pair,
family G: (x_j^4, x_j)), normalised so that sum_x d'_x <O_k|P_x|O_k> <= -1 for every orbit state O_k of V.
Signs of <O_k|P_x|O_k> relative to the Walsh readout are fixed here numerically; cert_verify.py rechecks exactly."""
import numpy as np, pickle, json
from fractions import Fraction
import readout as ro, pairbell as pb, class0 as c0
from sector_ops import P as PAULI
D=pickle.load(open('cert_first_moment.pkl','rb'))
LAB=ro.LAB; FAC=ro.FAC
# per-pair Bell action of P_u (x) P_v : image label and phase
B=pb.Bmat
def pair_action(u,v):
    M=B.conj()@np.kron(PAULI[u],PAULI[v])@B.T
    img=np.argmax(abs(M),axis=0); ph=M[img,np.arange(16)]
    assert np.allclose(abs(ph),1); return img,ph
where=np.full(65536,-1); where[LAB.reshape(-1)]=np.repeat(np.arange(8192),4)
pos=np.full(65536,-1); pos[LAB.reshape(-1)]=np.tile(np.arange(4),8192)
idx=np.array(np.unravel_index(np.arange(65536),(16,)*4)).T
def omega(L):
    fam=L>=65536; x=np.unravel_index(L%65536,(16,)*4)
    img=np.zeros((65536,4),int); ph=np.ones(65536,complex)
    for j in range(4):
        u=(x[j]^4) if fam else x[j]; v=x[j]
        im,p=pair_action(u,v); img[:,j]=im[idx[:,j]]; ph*=p[idx[:,j]]
    imgk=np.ravel_multi_index(img.T,(16,)*4)
    tgt=imgk[LAB]; assert np.all(where[tgt]==np.arange(8192)[:,None]), 'leaves orbit'
    i2=pos[tgt]
    om=(np.conj(FAC[np.arange(8192)[:,None],i2])*ph[LAB]*FAC).sum(axis=1)/4
    assert np.allclose(om.imag,0); return om.real
out=[]; G=np.zeros(8192)
for L,(n,dd) in sorted(D.items()):
    w=np.zeros(65536); w[L%65536]=1; wv=ro.walsh(w)
    if L>=65536: wv=ro.THETA*wv
    wv=wv[LAB].sum(axis=1)/4
    om=omega(L)
    k=np.argmax(abs(wv)); eps=int(np.sign(om[k]/wv[k])); assert np.allclose(om,eps*wv)
    dp=Fraction(n,dd)*eps
    out.append({'family':'G' if L>=65536 else 'L','x':[int(t) for t in np.unravel_index(L%65536,(16,)*4)],
                'num':dp.numerator,'den':dp.denominator})
    G+=float(dp)*om
print('labels',len(out),'max_k sum d omega =',G.max())
json.dump({'pairs':[[0,2],[4,6],[1,3],[5,7]],'convention':'cycle positions A0..A3=0..3, B0..B3=4..7; local label bits (xhi,xlo,zhi,zlo); G=4 is the high Z',
           'weights':out},open('cert_first_moment.json','w'),indent=0)

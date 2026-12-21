import numpy as np, pickle, time
import invariant as inv, blocks as bl
t0=time.time()
O=inv.Orbitals(); B=pickle.load(open('blocks.pkl','rb'))
P,S,nb=bl.load_A(); nA=len(P)
T=np.array(O.otype)
rep=np.array([r for r,_ in O.orep]); l0=np.array([l for _,l in O.orep])
tid,ts,tf=O.lookup(l0,rep)       # transpose orbital: V[l0,r]
rng=np.random.default_rng(3)
v=rng.normal(size=O.n); v=(v+v[tid])/2
# dense V
X=np.empty((8192,8192))
for i in range(0,8192,256):
    K=np.repeat(np.arange(i,i+256),8192); M=np.tile(np.arange(8192),256)
    ids,_,_=O.lookup(K,M); X[i:i+256]=v[ids].reshape(256,8192)
print('dense built',time.time()-t0,'symmetric',np.allclose(X,X.T),flush=True)
ev=np.linalg.eigvalsh(X)
stab=np.array([np.sum(P[:,k]==k) for k in range(8192)])
evb=[]
for j in range(nA):
    b=B['blocksV'][j]; m=len(b)
    if m==0: continue
    blk=(B['BV'][B['offV'][j]:B['offV'][j]+m*m]@v).reshape(m,m)
    d=1/np.sqrt(stab[b]); blk=blk*d[:,None]*d[None,:]
    evb.append(np.linalg.eigvalsh((blk+blk.T)/2))
evb=np.sort(np.concatenate(evb))
print('V spectra match:',len(evb),np.max(np.abs(np.sort(ev)-evb)),flush=True)
# U check: random Hermitian-consistent u
ua=rng.normal(size=O.n)*((T=='C')|(T=='R')); ub=rng.normal(size=O.n)*((T=='C')|(T=='I'))
Xu=np.empty((8192,8192),complex)
for i in range(0,8192,256):
    K=np.repeat(np.arange(i,i+256),8192); M=np.tile(np.arange(8192),256)
    ids,sg,fl=O.lookup(K,M)
    Xu[i:i+256]=(sg*(ua[ids]+1j*np.where(fl,-1,1)*ub[ids])).reshape(256,8192)
Xu=(Xu+Xu.conj().T)/2
# orbital values of the hermitised matrix at representatives
ua2=Xu[rep,l0].real; ub2=Xu[rep,l0].imag
evu=np.linalg.eigvalsh(Xu)
stabU=stab
evb=[]
for j in range(nA):
    b=B['blocksU'][j]; m=len(b)
    if m==0: continue
    sl=slice(B['offU'][j],B['offU'][j]+m*m)
    blk=((B['BUr'][sl]@ua2)+1j*(B['BUi'][sl]@ub2)).reshape(m,m)
    d=1/np.sqrt(stabU[b]); blk=blk*d[:,None]*d[None,:]
    assert np.allclose(blk,blk.conj().T)
    evb.append(np.linalg.eigvalsh(blk))
evb=np.sort(np.concatenate(evb))
print('U spectra match:',len(evb),np.max(np.abs(np.sort(evu)-evb)),'time',time.time()-t0)

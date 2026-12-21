import numpy as np
from itertools import product
from sector_ops import P, q, form, apply_T, apply_pauli, Dm
PAIRS=[(0,2),(4,6),(1,3),(5,7)]
# Bell basis on a pair (a,b): beta_t[j,k] = P_t[j,k]/2
beta=[P[t]/2 for t in range(16)]
Bmat=np.array([b.reshape(-1) for b in beta])  # 16 x 16, rows = beta_t
assert np.allclose(Bmat.conj()@Bmat.T,np.eye(16))
# S = D_a SWAP on pair (a first)
SW=np.zeros((16,16))
for j,k in product(range(4),repeat=2): SW[k*4+j,j*4+k]=1
S=np.kron(Dm,np.eye(4))@SW
# check T^2 acts as S on each pair: compare on random product-free state
rng=np.random.default_rng(2)
psi=rng.normal(size=(4,)*8)+1j*rng.normal(size=(4,)*8)
t2=apply_T(apply_T(psi))
x=psi
for a,b in PAIRS:
    t=np.moveaxis(x,[a,b],[0,1]).reshape(16,-1)
    t=(S@t).reshape((4,4)+(4,)*6)
    x=np.moveaxis(t,[0,1],[a,b])
assert np.allclose(x,t2); print('T^2 = tensor of D_a SWAP on the four pairs: OK')
# S in Bell basis
Sb=Bmat.conj()@S@Bmat.T
perm={}
for t in range(16):
    nz=np.flatnonzero(abs(Sb[:,t])>1e-9); assert len(nz)==1
    perm[t]=(nz[0],Sb[nz[0],t])
print('S on Bell labels t->(t2,phase):',{t:(int(v[0]),complex(np.round(v[1],6))) for t,v in perm.items()})

# ---- T on product Bell basis ----
def bell_amps(psi):
    x=psi
    out=None
    # map site pairs to Bell labels: amplitude psi_tau = <beta_tau|psi>
    t=x
    for a,b in PAIRS:
        pass
    t=np.transpose(x,[a for pr in PAIRS for a in pr]).reshape(16,16,16,16)
    for ax in range(4):
        t=np.moveaxis(np.tensordot(Bmat.conj(),t,axes=([1],[ax])),0,ax)
    return t.reshape(-1)
def from_bell(v):
    t=v.reshape(16,16,16,16)
    for ax in range(4):
        t=np.moveaxis(np.tensordot(Bmat.T,t,axes=([1],[ax])),0,ax)
    t=t.reshape((4,)*8)
    order=[a for pr in PAIRS for a in pr]
    return np.transpose(t,np.argsort(order))
psi=rng.normal(size=(4,)*8)+1j*rng.normal(size=(4,)*8)
assert np.allclose(from_bell(bell_amps(psi)),psi)
# monomial check for T: image of each basis vector
N=16**4
Tperm=np.zeros(N,int); Tph=np.zeros(N,complex)
# compute T on Bell basis via a few batched applications: use linearity with random phases per label
# do it label by label in blocks (cheap enough: 65536 applications is slow) -> instead apply T to
# the matrix of all basis vectors would be 65536^2; use structure: T maps pair-Bell product to product.
# Derive per-pair action: T sends pair j to pair tau(j) with local map.
def T_on_product(ts):
    v=np.zeros(N,complex); v[np.ravel_multi_index(ts,(16,)*4)]=1
    w=bell_amps(apply_T(from_bell(v)))
    k=np.flatnonzero(abs(w)>1e-9); assert len(k)==1
    return k[0], w[k[0]]
tests=[tuple(rng.integers(0,16,4)) for _ in range(40)]
imgs=[T_on_product(ts) for ts in tests]
print('T monomial on product pair-Bell basis: checked',len(tests))

# ---- full monomial map of T on product labels (per-pair factorisation, verified on samples) ----
def single(j,t):
    ts=[0,0,0,0]; ts[j]=t
    k,ph=T_on_product(tuple(ts))
    return np.unravel_index(k,(16,)*4), ph
base_k,base_ph=T_on_product((0,0,0,0))
base=np.unravel_index(base_k,(16,)*4)
pmap={}  # source pair j -> (target pair, label map, phase map relative)
for j in range(4):
    lab=[];phs=[]
    for t in range(16):
        k,ph=single(j,t)
        diff=[i for i in range(4) if k[i]!=base[i]]
        lab.append(k); phs.append(ph/base_ph)
    tgt=[i for i in range(4) if any(lab[t][i]!=base[i] for t in range(16))]
    assert len(tgt)==1; tgt=tgt[0]
    pmap[j]=(tgt,[int(lab[t][tgt]) for t in range(16)],np.array(phs))
def T_label(ts):
    out=[0]*4; ph=base_ph
    for j,t in enumerate(ts):
        tgt,lm,pm=pmap[j]
        out[tgt]=lm[t]; ph*=pm[t]
    # base labels for untouched? all pairs are mapped
    return tuple(out),ph
for ts in tests[:40]:
    k,ph=T_on_product(ts)
    o,p2=T_label(ts)
    assert np.ravel_multi_index(o,(16,)*4)==k and abs(ph-p2)<1e-9
print('T factorises over pairs on Bell labels:',{j:pmap[j][0] for j in pmap})

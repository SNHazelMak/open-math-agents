"""Sector symmetries as monomial maps on pair-Bell labels and induced permutations of the 8192 orbit states."""
import numpy as np
from itertools import product
from sector_ops import P, apply_local, Dm
import pairbell as pb

N=pb.N
def perm_sites(psi,src_to_dst):
    # content at position s moves to position src_to_dst[s]
    return np.moveaxis(psi,list(range(8)),list(src_to_dst))
def op_RA(psi):
    out=perm_sites(psi,[1,2,3,0,4,5,6,7]); return apply_local(out,Dm,0)
def op_swapAB(psi):
    return perm_sites(psi,[4,5,6,7,0,1,2,3])
def op_reflect_unitary(psi):  # D_0 D_4 rho  (antiunitary part K applied separately)
    out=perm_sites(psi,[0,3,2,1,4,7,6,5]); out=apply_local(out,Dm,0); return apply_local(out,Dm,4)
def ququart_gate(name):
    I2=np.eye(2); H=np.array([[1,1],[1,-1]])/np.sqrt(2); Sg=np.diag([1,1j]); Z=np.diag([1,-1])
    # index k = 2h + l : kron(high, low)
    if name=='Hl': return np.kron(I2,H)
    if name=='Sl': return np.kron(I2,Sg)
    if name=='Sh': return np.kron(Sg,I2)
    if name=='CZ': return np.diag([1,1,1,-1]).astype(complex)
    if name=='CNOThl':  # control high, target low
        M=np.zeros((4,4)); 
        for h in range(2):
            for l in range(2): M[2*h+(l^h),2*h+l]=1
        return M
    raise KeyError(name)
def op_cliff(name,cyc):
    c=ququart_gate(name)
    assert np.allclose(c@Dm,Dm@c)
    def f(psi):
        for s in (range(4) if cyc=='A' else range(4,8)): psi=apply_local(psi,c,s)
        return psi
    return f

def monomial(op):
    def single(ts):
        v=np.zeros(N,complex); v[np.ravel_multi_index(ts,(16,)*4)]=1
        w=pb.bell_amps(op(pb.from_bell(v)))
        k=np.flatnonzero(abs(w)>1e-9); assert len(k)==1,len(k)
        return k[0],w[k[0]]
    bk,bph=single((0,0,0,0)); base=np.unravel_index(bk,(16,)*4)
    idx=np.array(list(product(range(16),repeat=4)))
    img=np.zeros((N,4),int); ph=np.full(N,bph,complex)
    # pair targets: vary each pair
    used=set()
    for j in range(4):
        labs=[];phs=[]
        for t in range(16):
            ts=[0]*4; ts[j]=t; k,p=single(tuple(ts)); labs.append(np.unravel_index(k,(16,)*4)); phs.append(p/bph)
        tg=[i for i in range(4) if any(l[i]!=base[i] for l in labs)]
        assert len(tg)==1; tg=tg[0]; used.add(tg)
        img[:,tg]=np.array([l[tg] for l in labs])[idx[:,j]]; ph*=np.array(phs)[idx[:,j]]
    assert len(used)==4
    imgk=np.ravel_multi_index(img.T,(16,)*4)
    rng=np.random.default_rng(3)
    for k in rng.integers(0,N,40):
        kk,p2=single(tuple(idx[k])); assert kk==imgk[k] and abs(p2-ph[k])<1e-9
    return imgk,ph

def induced_on_orbits(imgk,lab):
    where=np.full(N,-1); where[lab.reshape(-1)]=np.repeat(np.arange(len(lab)),4)
    tgt=where[imgk[lab]]
    assert np.all(tgt==tgt[:,:1]) and np.all(tgt>=0)
    return tgt[:,0]

GENS=['RA','swapAB','reflect','Hl_A','Sl_A','Sh_A','CZ_A','CNOThl_A']
def generators():
    ops={'RA':op_RA,'swapAB':op_swapAB,'reflect':op_reflect_unitary}
    for nm in ['Hl','Sl','Sh','CZ','CNOThl']: ops[nm+'_A']=op_cliff(nm,'A')
    return ops

if __name__=='__main__':
    o=np.load('orbits.npz'); lab=o['lab']
    ops=generators(); perms={}
    for nm,op in ops.items():
        imgk,ph=monomial(op)
        perms[nm]=induced_on_orbits(imgk,lab)
        print(nm,'ok; fixed orbits',int(np.sum(perms[nm]==np.arange(8192))),flush=True)
    np.savez_compressed('orbit_perms.npz',**perms)
    # orbits of the group on the 8192 orbit states
    parent=np.arange(8192)
    changed=True
    while changed:
        changed=False
        for p in perms.values():
            new=np.minimum(parent,parent[p]); new2=new.copy(); np.minimum.at(new2,p,new)
            if np.any(new2!=parent): changed=True
            parent=new2
        while True:
            pp=parent[parent]
            if np.array_equal(pp,parent): break
            parent=pp
    print('group orbits on orbit-states:',len(np.unique(parent)),np.bincount(np.unique(parent,return_counts=True)[1]).nonzero())

"""A-character blocks of Gamma-invariant V (real) and U (Hermitian) in terms of orbital variables.
Variables: v[O] (real), ua[O] (Re u, types C,R), ub[O] (Im u, types C,I)."""
import numpy as np, pickle, time
import scipy.sparse as sps
import invariant as inv
NK=8192
def load_A():
    with open('A_group.pkl','rb') as f: G=pickle.load(f)
    P=np.stack([g[0] for g in G]); S=np.stack([g[1] for g in G]).astype(np.int64)
    assert not any(g[2] for g in G)
    nb=int(np.log2(len(G))); assert 2**nb==len(G)
    return P,S,nb
def build(O,verbose=True):
    t0=time.time()
    P,S,nb=load_A(); nA=len(P)
    chi=np.array([[(-1)**bin(c&j).count('1') for c in range(nA)] for j in range(nA)],np.int64)  # chi[j,c]
    orb_min=P.min(axis=0); reps=np.unique(orb_min)
    # stabilisers
    stabV={}; stabU={}
    for k in reps:
        st=np.flatnonzero(P[:,k]==k)
        allowedV=np.all(chi[:,st]==1,axis=1)
        allowedU=np.all(chi[:,st]*S[st,k][None,:]==1,axis=1)
        stabV[k]=allowedV; stabU[k]=allowedU
    T=np.array(O.otype)
    hasA=(T=='C')|(T=='R'); hasB=(T=='C')|(T=='I')
    # index of each rep inside each block
    blocksV={j:[k for k in reps if stabV[k][j]] for j in range(nA)}
    blocksU={j:[k for k in reps if stabU[k][j]] for j in range(nA)}
    posV={j:{k:i for i,k in enumerate(b)} for j,b in blocksV.items()}
    posU={j:{k:i for i,k in enumerate(b)} for j,b in blocksU.items()}
    if verbose:
        sv=[len(b) for b in blocksV.values()]; su=[len(b) for b in blocksU.values()]
        print('A-orbit reps',len(reps),'V block sizes max/sum sq',max(sv),sum(x*x for x in sv),
              'U block sizes max/sum sq',max(su),sum(x*x for x in su),flush=True)
    # entries: for each (k,l) rep pair, for each c: lookup (k, c(l))
    rowsV=[];colsV=[];valsV=[]   # row index = global entry index in V blocks
    rowsUr=[];colsUr=[];valsUr=[]; rowsUi=[];colsUi=[];valsUi=[]
    offV={};offU={}; n=0
    for j in range(nA):
        offV[j]=n; n+=len(blocksV[j])**2
    nV=n; n=0
    for j in range(nA):
        offU[j]=n; n+=len(blocksU[j])**2
    nU=n
    for a,k in enumerate(reps):
        K=np.full(nA*len(reps),k); L=np.repeat(reps,nA); C=np.tile(np.arange(nA),len(reps))
        M=P[C,L]
        ids,sg,fl=O.lookup(K,M)
        ids=ids.reshape(len(reps),nA); sg=sg.reshape(len(reps),nA).astype(np.int64); fl=fl.reshape(len(reps),nA)
        sc=S[np.arange(nA)[None,:],reps[:,None]]  # s_c(l)
        for b,l in enumerate(reps):
            jsV=[j for j in range(nA) if stabV[k][j] and stabV[l][j]]
            jsU=[j for j in range(nA) if stabU[k][j] and stabU[l][j]]
            u,inv_=np.unique(ids[b],return_inverse=True)
            if jsV:
                # coefficient of v[u[q]] in block j entry = sum_c chi[j,c] [ids==u[q]]
                Mq=np.zeros((len(u),nA)); np.add.at(Mq,(inv_,np.arange(nA)),1)
                coef=Mq@chi[jsV].T  # (len(u), len(js))
                for t,j in enumerate(jsV):
                    e=offV[j]+posV[j][k]*len(blocksV[j])+posV[j][l]
                    nz=np.flatnonzero(coef[:,t])
                    rowsV+= [e]*len(nz); colsV+=list(u[nz]); valsV+=list(coef[nz,t])
            if jsU:
                w=chi[:,:]  # placeholder
                sgn=sc[b]*sg[b]                 # s_c(l)*sigma
                phi=np.where(fl[b],-1,1)
                Ma=np.zeros((len(u),nA)); np.add.at(Ma,(inv_,np.arange(nA)),sgn*hasA[ids[b]])
                Mb=np.zeros((len(u),nA)); np.add.at(Mb,(inv_,np.arange(nA)),sgn*phi*hasB[ids[b]])
                ca=Ma@chi[jsU].T; cb=Mb@chi[jsU].T
                for t,j in enumerate(jsU):
                    e=offU[j]+posU[j][k]*len(blocksU[j])+posU[j][l]
                    nz=np.flatnonzero(ca[:,t]); rowsUr+=[e]*len(nz); colsUr+=list(u[nz]); valsUr+=list(ca[nz,t])
                    nz=np.flatnonzero(cb[:,t]); rowsUi+=[e]*len(nz); colsUi+=list(u[nz]); valsUi+=list(cb[nz,t])
        if verbose and a%50==0: print('row rep',a,len(reps),time.time()-t0,flush=True)
    no=O.n
    BV=sps.csr_matrix((valsV,(rowsV,colsV)),shape=(nV,no))
    BUr=sps.csr_matrix((valsUr,(rowsUr,colsUr)),shape=(nU,no))   # real part = BUr @ ua
    BUi=sps.csr_matrix((valsUi,(rowsUi,colsUi)),shape=(nU,no))   # imag part = BUi @ ub
    return dict(BV=BV,BUr=BUr,BUi=BUi,blocksV={j:np.array(b) for j,b in blocksV.items()},
                blocksU={j:np.array(b) for j,b in blocksU.items()},offV=offV,offU=offU,reps=reps)
if __name__=='__main__':
    t0=time.time(); O=inv.Orbitals()
    B=build(O)
    print('nnz V',B['BV'].nnz,'nnz U',B['BUr'].nnz,B['BUi'].nnz,'time',time.time()-t0)
    with open('blocks.pkl','wb') as f: pickle.dump(B,f)

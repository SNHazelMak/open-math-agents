"""Skeptic r5: independent metric recompute on saved (8,4) states and check of r5s3's non-hexacode AME(6,4) claim."""
import itertools, numpy as np, json
from engine.core import Problem as AME

def my_errs(psi, n, d):
    psi = psi.reshape((d,)*n); psi = psi/np.linalg.norm(psi)
    out=[]
    for S in itertools.combinations(range(n), n//2):
        if 0 not in S: continue
        T=[i for i in range(n) if i not in S]
        M=np.transpose(psi, list(S)+T).reshape(d**len(S), -1)
        rho=np.einsum('ab,cb->ac', M, M.conj())
        D=d**len(S); out.append(np.sqrt(np.sum(np.abs(D*rho-np.eye(D))**2)/D))
    return np.array(out)

for run in ["20261210-005137_r5s3","20261210-000019_r5s1"]:
    for s in (0,1):
        psi=np.load(f"runs/{run}/state_n8_d4_s{s}.npy")
        e=my_errs(psi,8,4); c=AME(8,4).cut_errors(psi.reshape((4,)*8))
        print(run,s,"mine",e.max(),"core",c.max(),"diff",abs(np.sort(e)-np.sort(c)).max(), "norm",np.linalg.norm(psi))

# r5s3 AME(6,4) Z8 phase state
def r5s3_state(order):
    psi=np.zeros((4,)*6,complex)
    for x in itertools.product(range(4),repeat=6):
        b=[(xi&1,xi>>1) if order==0 else (xi>>1,xi&1) for xi in x]
        nx=lambda i:((i-1)%5)+1
        f=0
        for i in range(1,6):
            f+=4*(b[0][0]*b[i][1]+b[0][1]*b[i][0]+b[i][0]*b[nx(i+2)][0]+b[i][0]*b[nx(i+2)][1]+b[i][0]*b[nx(i+3)][1])
            f+=7*b[0][1]*b[i][1]
        psi[x]=np.exp(2j*np.pi*f/8)
    return psi/np.linalg.norm(psi)
mul=np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]])
G=[[1,0,0,1,2,2],[0,1,0,2,1,2],[0,0,1,2,2,1]]
hexa=np.zeros((4,)*6,complex)
for m in itertools.product(range(4),repeat=3):
    c=[0]*6
    for r in range(3):
        for j in range(6): c[j]^=mul[m[r],G[r][j]]
    hexa[tuple(c)]=1
hexa/=np.linalg.norm(hexa)
def kempe_fast(T):
    # sum T[a,b,c]T[d,e,f]T[g,h,i] conj T[d,b,i] conj T[a,h,f] conj T[g,e,c]
    X=np.einsum('abc,dbi->acdi',T,T.conj())   # a,c,d,i
    Y=np.einsum('def,ahf->deah',T,T.conj())   # d,e,a,h
    Z=np.einsum('ghi,gec->hiec',T,T.conj())   # h,i,e,c
    W=np.einsum('acdi,deah->ciheh'[:0]+'acdi,deah->cieh',X,Y)
    return np.einsum('cieh,hiec->',W,Z)
def kempe(psi,A,B,C):
    T=np.transpose(psi,A+B+C).reshape(16,16,16)
    return np.einsum('abc,def,ghi,dbi,aheg->',T,T,T,T.conj(),np.ones(1),optimize=True) if False else \
        kempe_fast(T)
parts=[]
for A in itertools.combinations(range(6),2):
    rest=[i for i in range(6) if i not in A]
    for B in [list(itertools.combinations(rest,2))[0]]:
        C=[i for i in rest if i not in B]; parts.append((list(A),list(B),C))
res={}
for name,psi in [("hexa",hexa),("r5s3_o0",r5s3_state(0)),("r5s3_o1",r5s3_state(1))]:
    e=my_errs(psi,6,4); k=np.array([kempe(psi,*p) for p in parts])
    res[name]=k
    print(name,"max_err",e.max(),"kempe multiset",np.unique(np.round(k.real,6)), "imag max",abs(k.imag).max())


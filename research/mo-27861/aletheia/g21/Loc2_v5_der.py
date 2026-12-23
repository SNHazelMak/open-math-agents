# Loc2 verifier part 3: dim Der(M) over F_q (upper bound for dim over Q), q = 1000003.
from fractions import Fraction as F
import pickle, numpy as np
q=1000003
d=pickle.load(open('Loc2_v1_lie.pkl','rb'))
n=41
def m(a,b): return (a%q)*pow(b,-1,q)%q
# structure constants mod q: C[i][j] = vector
C=np.zeros((n,n,n),dtype=np.int64)
for i in range(n):
    for j in range(n):
        for k,(a,b) in d['T'][i][j].items(): C[i,j,k]=m(a,b)
gens=[0,1,2,3,4,5,6]   # h,s1,s2,x1..x4
U=len(gens)*n
D={}
for t,g in enumerate(gens):
    Mx=np.zeros((n,U),dtype=np.int64)
    for r in range(n): Mx[r,t*n+r]=1
    D[g]=Mx
# chain for x5..x38: first single-term entry [x_i,x_j]=c x_k with i,j<k
X=lambda k:k+2
chain={}
for i in range(3,n):
    for j in range(i+1,n):
        nz=np.nonzero(C[i,j])[0]
        if len(nz)==1:
            k=nz[0]
            if k>max(i,j) and k not in chain: chain[k]=(i,j,C[i,j,k])
order=sorted(chain)
assert order==list(range(X(5),n))
def ad_left(v):  # matrix of y -> [v,y], v basis index
    return C[v].T  # (k, j)
for k in order:
    i,j,c=chain[k]
    # D[b_k] = ([D b_i, b_j] + [b_i, D b_j]) / c ; [u, b_j] = -ad(b_j) u
    t1=(-(C[j].T) @ D[i])%q   # [D b_i,b_j] = -[b_j, D b_i]
    t2=(C[i].T @ D[j])%q
    D[k]=((t1+t2)%q)*pow(int(c),-1,q)%q
rows=[]
for i in range(n):
    for j in range(i+1,n):
        lhs=np.zeros((n,U),dtype=np.int64)
        for k in np.nonzero(C[i,j])[0]: lhs=(lhs+C[i,j,k]*D[k])%q
        rhs=((-(C[j].T) @ D[i]) + (C[i].T @ D[j]))%q
        rows.append((lhs-rhs)%q)
A=np.vstack(rows)%q
# rank mod q
A=A.copy(); r=0; R,Cc=A.shape
for c in range(Cc):
    piv=np.nonzero(A[r:,c])[0]
    if len(piv)==0: continue
    p=r+piv[0]; A[[r,p]]=A[[p,r]]
    A[r]=A[r]*pow(int(A[r,c]),-1,q)%q
    nzr=np.nonzero(A[:,c])[0]; nzr=nzr[nzr!=r]
    if len(nzr): A[nzr]=(A[nzr]-np.outer(A[nzr,c],A[r]))%q
    r+=1
    if r==R: break
print("unknowns",U,"rank",r,"dim Der over F_q =",U-r)

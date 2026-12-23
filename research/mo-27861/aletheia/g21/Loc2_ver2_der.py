# Loc2 ver2: weight-zero derivations of the rebuilt algebra, mod two primes.
import pickle, numpy as np
d=pickle.load(open('Loc2_ver2_alg.pkl','rb')); n=41
wt=[0,2,-2]+[1,-1,1,-1,0,2,0,-2,3,1,-1,-3,3,1,-1,-3,4,2,0,-2,-4,5,3,1,-1,-3,-5,5,3,1,-1,-3,-5,4,2,0,-2,-4]
for q in (1000003, 998244353):
    C=np.zeros((n,n,n),dtype=np.int64)
    for i in range(n):
        for j in range(n):
            for k,(a,b) in d['T'][i][j].items(): C[i,j,k]=(a%q)*pow(b,-1,q)%q
    var={}
    for i in range(n):
        for j in range(n):
            if wt[i]==wt[j]: var[(i,j)]=len(var)   # D e_j has coefficient var(i,j) on e_i
    V=len(var); rows=[]
    for a in range(n):
        for b in range(a+1,n):
            # D[a,b] - [Da,b] - [a,Db] = 0, component k
            R=np.zeros((n,V),dtype=np.int64)
            for m in range(n):
                c=C[a,b,m]
                if c:
                    for k in range(n):
                        if (k,m) in var: R[k,var[(k,m)]]+=c
            for i in range(n):
                if (i,a) in var:
                    for k in range(n): R[k,var[(i,a)]]-=C[i,b,k]
                if (i,b) in var:
                    for k in range(n): R[k,var[(i,b)]]-=C[a,i,k]
            R%=q; rows.append(R[np.any(R,axis=1)])
    A=np.vstack(rows)%q; r=0
    for c in range(V):
        piv=np.nonzero(A[r:,c])[0]
        if len(piv)==0: continue
        p=r+piv[0]; A[[r,p]]=A[[p,r]]
        A[r]=A[r]*pow(int(A[r,c]),-1,q)%q
        nz=np.nonzero(A[:,c])[0]; nz=nz[nz!=r]
        if len(nz): A[nz]=(A[nz]-(A[nz,c][:,None]*A[r][None,:])%q)%q
        r+=1
        if r==A.shape[0]: break
    w0=sum(1 for x in wt if x==0)
    print("q",q,"weight-0 unknowns",V,"rank",r,"dim Der_0 =",V-r,"; dim ad(M_0) =",w0-1)

from math import isqrt, gcd
from functools import reduce
def step(F):
    A,B,C=F; r=isqrt(B*B+4*A*C); b=(B+r)//(2*A)
    D=C+B*b-A*b*b; M=2*A*b-B; G=(D,b*M,A*b*b); e=reduce(gcd,G)
    return b,(G[0]//e,G[1]//e,G[2]//e),e
def mm(X,Y):
    return [[X[0][0]*Y[0][0]+X[0][1]*Y[1][0],X[0][0]*Y[0][1]+X[0][1]*Y[1][1]],[X[1][0]*Y[0][0]+X[1][1]*Y[1][0],X[1][0]*Y[0][1]+X[1][1]*Y[1][1]]]
good=[];bad=0;eq=0;tot=0;small=[]
for k in range(2,4000):
    a=isqrt(k)
    if a*a==k: continue
    gg=k-a*a; isgood=(2*a*a)%gg==0
    F=(1,0,k); digs=[]
    for i in range(6):
        b,F,e=step(F); digs.append(b)
    # U_n via recurrence: U_{n+1}=b_n U_n + b_{n-1} U_{n-1}; U_0=1,U_1=a+sqrt k
    A=[1,a];C=[0,1]
    for n in range(1,6):
        A.append(digs[n]*A[n]+digs[n-1]*A[n-1]); C.append(digs[n]*C[n]+digs[n-1]*C[n-1])
    Mx=[[1,0],[0,1]]
    for n in range(1,6):
        Mx=mm(Mx,[[digs[n-1],digs[n-1]],[1,0]])
        g=gcd(A[n],C[n]); cm=reduce(gcd,sum(Mx,[]))
        tot+=1
        if g==cm: eq+=1
        Nn=abs(A[n]**2-k*C[n]**2)//(g*g)
        if isgood and n==2: good.append((k,Nn))
        if not isgood and n>=3 and Nn<a: small.append((k,n,Nn,g,digs[:n]))
print("g==cont(M)",eq,"/",tot)
print("good n=2 norms set",set(x[1] for x in good))
print("nongood n>=3 with N(U/g)<a:",len(small),small[:10])

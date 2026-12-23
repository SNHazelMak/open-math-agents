import sys
from math import isqrt, gcd
from functools import reduce
def step(F):
    A,B,C=F; D_=B*B+4*A*C; r=isqrt(D_); b=(B+r)//(2*A)
    D=C+B*b-A*b*b; M=2*A*b-B; G=(D,b*M,A*b*b); e=reduce(gcd,G)
    return b,(G[0]//e,G[1]//e,G[2]//e),e
def sqf(n):
    u=1;d=2
    while d*d<=n:
        while n%(d*d)==0: n//=d*d
        if n%d==0: u*=d; n//=d
        d+=1
    return u*n
def leg(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def matmul(X,Y):
    return [[X[0][0]*Y[0][0]+X[0][1]*Y[1][0],X[0][0]*Y[0][1]+X[0][1]*Y[1][1]],[X[1][0]*Y[0][0]+X[1][1]*Y[1][0],X[1][0]*Y[0][1]+X[1][1]*Y[1][1]]]
K=int(sys.argv[1]); L=int(sys.argv[2])
intcount=0; nongood=0; ex=[]
for k in range(2,K):
    a=isqrt(k)
    if a*a==k: continue
    g=k-a*a
    good=(2*a*a)%g==0
    F=(1,0,k); 
    for i in range(L):
        b,F,e=step(F)
        if i>=0 and F[0]==1 and not good:
            intcount+=1
            if len(ex)<10: ex.append((k,i+1,F))
    if not good: nongood+=1
print("nongood",nongood,"int x_i hits",intcount,ex)

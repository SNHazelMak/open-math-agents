import sys
from math import isqrt, gcd
from functools import reduce
def step(F):
    A,B,C=F; r=isqrt(B*B+4*A*C); b=(B+r)//(2*A)
    D=C+B*b-A*b*b; M=2*A*b-B; G=(D,b*M,A*b*b); e=reduce(gcd,G)
    return b,(G[0]//e,G[1]//e,G[2]//e),e
from sympy import factorint
def sqf(n):
    r=1
    for p,v in factorint(n).items():
        if v%2: r*=p
    return r
def sqf_old(n):
    u=1;d=2
    while d*d<=n:
        while n%(d*d)==0: n//=d*d
        if n%d==0: u*=d; n//=d
        d+=1
    return u*n
def factor(n):
    return factorint(n)
def factor_old(n):
    f={};d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def leg(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def mm(X,Y):
    return [[X[0][0]*Y[0][0]+X[0][1]*Y[1][0],X[0][0]*Y[0][1]+X[0][1]*Y[1][1]],[X[1][0]*Y[0][0]+X[1][1]*Y[1][0],X[1][0]*Y[0][1]+X[1][1]*Y[1][1]]]
def vp(n,p):
    c=0
    while n%p==0: n//=p;c+=1
    return c
K=int(sys.argv[1]); L=int(sys.argv[2])
tf=0; tfbal=0; ex=[]
for k in range(2,K):
    a=isqrt(k)
    if a*a==k: continue
    g=k-a*a
    if (2*a*a)%g==0: continue
    u=sqf(k); j=isqrt(k//u)
    F=(1,0,k); Mx=[[1,0],[0,1]]; P=1; digs=[]
    for N in range(1,L+1):
        b,F,e=step(F); digs.append(b); Mx=mm(Mx,[[b,b],[1,0]]); P*=b
        if N<3: continue
        # candidate tail digit q = next digit
        qq=(F[1]+isqrt(F[1]**2+4*F[0]*F[2]))//(2*F[0])
        if qq>10**18: break
        T=qq*(qq+4)
        if sqf(T)!=u: continue
        c=isqrt(T//u)
        tf+=1
        cont=reduce(gcd,[Mx[0][0],Mx[0][1],Mx[1][0],Mx[1][1]])
        ok=True
        for p,v in factor(P).items():
            if p==2 or (2*j*c)%p==0: continue
            ls=leg(u,p)
            if ls==-1 and v!=2*vp(cont,p): ok=False;break
            if ls==0 and v-2*vp(cont,p)>1: ok=False;break
        if ok:
            tfbal+=1
            if len(ex)<8: ex.append((k,N,digs[:],qq))
print("terminal-field candidates",tf,"passing inert/ramified balance",tfbal,ex)


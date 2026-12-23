from math import isqrt, gcd
import sys
def step(A,B,C):
    D=B*B+4*A*C
    w=(B+isqrt(D))//(2*A)
    A2,B2,C2=C+B*w-A*w*w, w*(2*A*w-B), A*w*w
    g=gcd(gcd(A2,B2),C2); return w,g,(A2//g,B2//g,C2//g)
KMAX=int(sys.argv[1]); STEPS=int(sys.argv[2])
eqcount=0; tot=0; ex=[]
for k in range(2,KMAX):
    a=isqrt(k)
    if a*a==k: continue
    g=k-a*a
    if (2*a*a)%g==0: continue
    A,B,C=1,0,k
    for i in range(STEPS):
        w,e,(A,B,C)=step(A,B,C)
        tot+=1
        if e==w and i>=1:
            eqcount+=1
            if len(ex)<15: ex.append((k,i,w,(A,B,C)))
print('steps',tot,'with e==w (i>=1):',eqcount)
for x in ex: print(x)

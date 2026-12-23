# Is Pi_m = x_1...x_m (= C_m x_m + D_m) ever an algebraic integer on a non-good real orbit?
from math import isqrt, gcd
import sys
def step(A,B,C):
    D=B*B+4*A*C
    w=(B+isqrt(D))//(2*A)
    A2,B2,C2=C+B*w-A*w*w, w*(2*A*w-B), A*w*w
    g=gcd(gcd(A2,B2),C2); return w,(A2//g,B2//g,C2//g)
KMAX=int(sys.argv[1]); STEPS=int(sys.argv[2])
hits=[]; good_first=[]
for k in range(2,KMAX):
    a=isqrt(k)
    if a*a==k: continue
    g=k-a*a; good=(2*a*a)%g==0
    A,B,C=1,0,k
    Cm,Dm=0,1   # bottom row of M_{0..m-1}; start identity bottom row (0,1)
    first=None
    for m in range(1,STEPS+1):
        w,(A,B,C)=step(A,B,C)          # w=b_{m-1}, form now of x_m
        Cm,Dm = Cm*w+Dm, Cm*w           # (C,D)*[[w,w],[1,0]]
        c=Cm
        if (c*B)%A==0 and (c*c*C)%A==0:
            first=m; break
        if A>10**80: break
    if good: good_first.append(first)
    elif first is not None: hits.append((k,first))
print('non-good integral Pi hits:',len(hits),hits[:20])
from collections import Counter
print('good k first m:',Counter(good_first))

from math import isqrt, gcd
from functools import reduce
def step(F):
    A,B,C=F; r=isqrt(B*B+4*A*C); b=(B+r)//(2*A)
    D=C+B*b-A*b*b; M=2*A*b-B; G=(D,b*M,A*b*b); e=reduce(gcd,G)
    return b,(G[0]//e,G[1]//e,G[2]//e),e
tests={'e|b':0,'e|gcd(bprev,b)*gcd(b,A)':0,'e|b*gcd(b,A)':0,'e|gcd(b,A)^2*gcd(bprev,b)':0, 'e|b*gcd(bprev,b)':0,'e|gcd(b^2, A*b, B, C)':0}
tot=0; mx=0
for k in range(2,6000):
    a=isqrt(k)
    if a*a==k: continue
    F=(1,0,k); bprev=None
    for i in range(7):
        A,B,C=F
        b,F2,e=step(F)
        if i>=1:
            tot+=1
            if b%e==0: tests['e|b']+=1
            if (gcd(bprev,b)*gcd(b,A))%e==0: tests['e|gcd(bprev,b)*gcd(b,A)']+=1
            if (b*gcd(b,A))%e==0: tests['e|b*gcd(b,A)']+=1
            if (gcd(b,A)**2*gcd(bprev,b))%e==0: tests['e|gcd(b,A)^2*gcd(bprev,b)']+=1
            if (b*gcd(bprev,b))%e==0: tests['e|b*gcd(bprev,b)']+=1
            if reduce(gcd,[b*b,A*b,B,C])%e==0: tests['e|gcd(b^2, A*b, B, C)']+=1
        bprev=b; F=F2
print(tot,tests)

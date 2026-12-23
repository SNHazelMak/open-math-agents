import sys
from math import gcd
from clean import *
# distinguished branch, general L: test simple continuant divisibility obstruction
# L odd: need alpha_{L-1} | j * b_1...b_{L-2}, j<=b_1 ; L even: g_{L-1} | a * b_2...b_{L-2}, a<=b_1
L=int(sys.argv[1]); BMAX=int(sys.argv[2])
def conts(prefix):
    al=[1,1]; ga=[0,1]; bs=[1]+prefix
    for j in range(2,len(prefix)+2):
        al.append(bs[j-1]*al[j-1]+bs[j-2]*al[j-2]); ga.append(bs[j-1]*ga[j-1]+bs[j-2]*ga[j-2])
    return al,ga
tot=0; fail=[]
def rec(prefix):
    global tot
    if len(prefix)==L-1:
        al,be,ga,de=T_of(prefix); p=1
        for x in prefix: p*=x
        if (2*be*de)%p: return
        t=2*be*de//p
        if t<prefix[-1]: return
        num = 2*be*ga if L%2==0 else 2*al*de
        if num%p: return
        q=num//p
        if q<=t: return
        tot+=1
        A,G=conts(prefix)
        if L%2==1:
            C=A[L-1]; inner=1
            for x in prefix[:-1]: inner*=x
        else:
            C=G[L-1]//prefix[0]; inner=1
            for x in prefix[1:-1]: inner*=x
        # minimal multiplier: C | x*inner  => x multiple of C/gcd(C,inner)
        need=C//gcd(C,inner)
        if need<=prefix[0]: fail.append((prefix+[t],q,C,need,info(prefix+[t],q)['a0']))
        return
    lo=prefix[-1] if prefix else 1
    for x in range(lo,BMAX+1): rec(prefix+[x])
rec([])
print('distinguished',tot,'simple-test failures',len(fail))
for f in fail[:40]: print(f)

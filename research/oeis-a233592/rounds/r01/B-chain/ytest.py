import sys
from fractions import Fraction as F
from clean import *
L=int(sys.argv[1]); BMAX=int(sys.argv[2])
cnt=0; nonint=[]
def rec(prefix):
    global cnt
    if len(prefix)==L-1:
        al,be,ga,de=T_of(prefix); p=1
        for x in prefix: p*=x
        for t,q in lastdigits(prefix):
            h=q-t; y=F(2*be*de*h, p*t); th=F(2*be*de,t)
            cnt+=1
            if y.denominator!=1 or th.denominator!=1: nonint.append((prefix+[t],q,y,th/p))
        return
    lo=prefix[-1] if prefix else 1
    for x in range(lo,BMAX+1): rec(prefix+[x])
rec([])
print(cnt,len(nonint))
for z in nonint[:30]: print(z)

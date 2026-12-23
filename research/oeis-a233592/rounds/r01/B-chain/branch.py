import sys
from clean import *
L=int(sys.argv[1]); BMAX=int(sys.argv[2])
dist=0; other=[]
def rec(prefix):
    global dist
    if len(prefix)==L-1:
        al,be,ga,de=T_of(prefix)
        P=1
        for x in prefix: P*=x
        for b,q in lastdigits(prefix):
            isd = (2*be*de == P*b)
            if isd: dist+=1
            else: other.append((prefix+[b],q))
        return
    lo=prefix[-1] if prefix else 1
    for x in range(lo,BMAX+1): rec(prefix+[x])
rec([])
print('distinguished',dist,'other',len(other))
for w,q in other: print(w,q,'h=q-b',q-w[-1], info(w,q)['a0'])

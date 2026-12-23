import sys, sympy
from clean import *
L=int(sys.argv[1]); BMAX=int(sys.argv[2])
tot=0; surv=[]
def rec(prefix):
    global tot
    if len(prefix)==L-1:
        for b,q in lastdigits(prefix):
            tot+=1
            D=q*(q+4); c=sqpart(D); u=D//(c*c)
            if u < (prefix[0]+1)**2: surv.append((prefix+[b],q,u,info(prefix+[b],q)['a0']))
        return
    lo=prefix[-1] if prefix else 1
    for x in range(lo,BMAX+1): rec(prefix+[x])
rec([])
print('total',tot,'u-survivors',len(surv))
for s in surv: print(s)

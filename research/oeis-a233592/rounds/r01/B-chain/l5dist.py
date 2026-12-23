import sys, sympy
from fractions import Fraction as F
from math import gcd
from clean import *
L=5; BMAX=int(sys.argv[1])
def conts(prefix):
    al=[1,1]; ga=[0,1]; bs=[1]+prefix
    for j in range(2,len(prefix)+2):
        al.append(bs[j-1]*al[j-1]+bs[j-2]*al[j-2]); ga.append(bs[j-1]*ga[j-1]+bs[j-2]*ga[j-2])
    return al,ga
rows=[]
def rec(prefix):
    if len(prefix)==L-1:
        al,be,ga,de=T_of(prefix); p=1
        for x in prefix: p*=x
        if (2*be*de)%p: return
        t=2*be*de//p
        if t<prefix[-1] or (2*al*de)%p: return
        q=2*al*de//p
        if q<=t: return
        s,m,n,o=prefix
        A,G=conts(prefix); g4=G[4]//s; a5=A[5]; a4=A[4]
        Jp=a5*g4+2*m*n
        rho=F(a5*a4*a4, s*s*g4*Jp)
        d=rho.denominator
        # denominators split
        fd=sympy.factorint(d)
        a0=1
        for pr,e in fd.items(): a0*=pr**((e+1)//2)
        rows.append((a0/s, prefix+[t], q, a0, 'den', fd, 'g4',sympy.factorint(g4),'Jp/gcd', sympy.factorint(Jp//gcd(Jp,a5*a4*a4))))
        return
    lo=prefix[-1] if prefix else 1
    for x in range(lo,BMAX+1): rec(prefix+[x])
rec([])
rows.sort(key=lambda r:r[0])
for r in rows[:25]: print(r)

from fractions import Fraction as F
from clean import *
import math
def eseq(word,q):
    L=len(word); e=[None]*(L+3)
    e[L+2]=(1,0); e[L+1]=(0,1)    # (A,B)= A + B*omega
    for i in range(L,0,-1):
        b=word[i-1]; e[i]=(b*(e[i+1][0]+e[i+2][0]), b*(e[i+1][1]+e[i+2][1]))
    e[0]=(e[1][0]+e[2][0], e[1][1]+e[2][1])
    return e
sols=[([8,8,15,50],52),([2,2,2,48],64),([1,2,6,9,30],32),([2,3,6,10,45],48),([1,1,12],18)]
for w,q in sols:
    S=math.sqrt(q*q+4*q); om=(q+S)/2; omc=(q-S)/2
    pre=w[:-1]; t=w[-1]
    al,be,ga,de=T_of(pre); p=1
    for x in pre: p*=x
    e_=al*de+be*ga; th=F(2*be*de,t)
    xi=float(e_-q*th)+float(th)*om
    eta=xi/p
    E=eseq(w,q)
    val=lambda v,o: v[0]+v[1]*o
    r1=val(E[1],om)/val(E[1],omc); r0=val(E[0],om)/val(E[0],omc); r2=val(E[2],om)/val(E[2],omc)
    print(w,q,'eta',eta,'1+om',1+om,'(1+om)^2',(1+om)**2,'e1/e1c',r1,'e0/e0c',r0,'e2/e2c',r2)

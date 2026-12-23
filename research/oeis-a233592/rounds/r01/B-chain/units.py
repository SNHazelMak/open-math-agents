from fractions import Fraction as F
from clean import *
# exact arithmetic in Q(omega), omega^2 = q*omega + q ; elements (A,B)=A+B*omega
def mul(u,v,q): 
    A,B=u; C,D=v
    return (A*C+B*D*q, A*D+B*C+B*D*q)
def conj(u,q): A,B=u; return (A+B*q, -B)
def norm(u,q): A,B=u; return A*A+q*A*B-q*B*B
def div(u,v,q):
    n=norm(v,q); w=mul(u,conj(v,q),q); return (F(w[0],1)/n, F(w[1],1)/n)
def eseq(word,q):
    L=len(word); e=[None]*(L+3)
    e[L+2]=(1,0); e[L+1]=(0,1)
    for i in range(L,0,-1):
        b=word[i-1]; e[i]=(b*(e[i+1][0]+e[i+2][0]), b*(e[i+1][1]+e[i+2][1]))
    e[0]=(e[1][0]+e[2][0], e[1][1]+e[2][1])
    return e
import sys
L=int(sys.argv[1]); BMAX=int(sys.argv[2])
cnt=0; branches={}
def rec(prefix):
    global cnt
    if len(prefix)==L-1:
        al,be,ga,de=T_of(prefix); p=1
        for x in prefix: p*=x
        e_=al*de+be*ga
        for t,q in lastdigits(prefix):
            th=F(2*be*de,t)
            eta=((F(e_)-q*th)/p, th/p)
            assert norm(eta,q)==1
            # find n with eta=(1+omega)^n
            u=(F(1),F(0)); n=0
            while u[1]<eta[1] and n<50:
                u=mul(u,(1,1),q); n+=1
            key = n if u==eta else ('nonunit',eta)
            branches[key]=branches.get(key,0)+1
            E=eseq(prefix+[t],q)
            xi=(F(e_)-q*th, th); nu=(xi[0]+p, xi[1])
            r=div(E[1], mul((1,1),nu,q), q)
            if cnt<3: print(prefix+[t],q,'eta',eta,'n',key,'e1/((1+w)(xi+p))',r)
            cnt+=1
        return
    lo=prefix[-1] if prefix else 1
    for x in range(lo,BMAX+1): rec(prefix+[x])
rec([])
print(cnt,branches)

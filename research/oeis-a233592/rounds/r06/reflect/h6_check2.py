import sys
sys.path.insert(0,'../gen2')
from tree import run
from fractions import Fraction as F
from math import gcd
from sympy import factorint
def vp(x,p):
    x=F(x)
    if x==0: return 99
    n,d=x.numerator,x.denominator; v=0
    while n%p==0: n//=p; v+=1
    while d%p==0: d//=p; v-=1
    return v
res=run(int(sys.argv[1]),int(sys.argv[2]))
tot=ok_b1=ok_b2=0; bad=[]; words=0
for (q,dd,digs,xn,yn,R,c0,u0) in res:
    if dd<2: continue
    words+=1
    pstar=R.numerator//gcd(R.numerator,c0)
    for b0 in list(range(1,digs[0]+1))+[pstar*m for m in (1,2,3,5)]:
        word=(b0,)+digs; N=len(word)
        X=[0]*(N+2); X[N]=-2; X[N+1]=1
        for n in range(N-1,-1,-1): X[n]=word[n]*(X[n+1]+X[n+2])
        A,B,C,D=1,0,0,1
        for b in word: A,B,C,D=A*b+B,A*b,C*b+D,C*b
        k=F(b0*b0*(q*q+4*q))/(R*R)
        lam=A*A-k*C*C
        assert X[0]**2-k*X[1]**2==lam*(q+4)
        j=F(b0*c0)/R
        for l in factorint(c0):
            if l==2: continue
            if vp(k,l)<0: continue
            if vp(j,l)!=0 or q%l==0: continue
            e=vp(c0,l); tot+=1
            if X[0]%l**e==0 and X[1]%l**e==0:
                ok_b1+=1
                m=(q+4)//l**(2*e)
                X0,X1=X[0]//l**e,X[1]//l**e
                lhs=F(X0*X1+m*A*C)
                if vp(lhs,l)>=1: ok_b2+=1
                else: bad.append(('cong',q,word,l,e))
            else: bad.append(('div',q,word,l,e,X[0],X[1]))
print('words',words,'prime cases',tot,'l^e|X0,X1',ok_b1,'congruence ok',ok_b2,'bad',len(bad),bad[:6])

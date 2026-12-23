from fractions import Fraction as F
from sympy import factorint
from math import isqrt
def smp(n):
    a=1
    for p,e in factorint(n).items(): a*=p**((e+1)//2)
    return a
def qratio(word):
    A,B,C,D=1,0,0,1
    for b in word: A,B,C,D=A*b+B,A*b,C*b+D,C*b
    return F(2*B*D,2*A*C-A*D-B*C)
bad=[];minr=None
for b in range(1,200):
    T=2*b*(b+1)*(b+2); q=2*b*(b+2)**2
    assert qratio((1,b,b,b,T))==q
    assert T<q
    # x_1 = word (b,b,b,T) applied to alpha; R = S x1/(1+x1)
    D=q*q+4*q
    # compute x_1 exactly in Q(S): (u,v)
    u,v=F(q,2),F(1,2)
    for d in reversed((b,b,b,T)):
        n=u*u-v*v*D; u,v=d*(1+u/n), d*(-v/n)
    # R = S*x/(1+x): x/(1+x) = 1 - 1/(1+x)
    n=(1+u)**2-v*v*D; w_u,w_v=1-(1+u)/n, v/n
    assert w_u==0
    R=w_v*D
    assert R==2*b*(b+1)*(b+2), (b,R)
    X=F(R*R)/(D-R*R); ps=smp(X.numerator)
    r=F(ps,b)
    minr=r if minr is None or r<minr else minr
    if ps<=b: bad.append(b)
print('Lemma F ok for b<200; min p*/b =',minr,'bad',bad)

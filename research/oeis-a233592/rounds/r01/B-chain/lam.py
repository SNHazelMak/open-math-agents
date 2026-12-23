from fractions import Fraction as F
from clean import *
sols=[([8,8,15,50],52),([33,33,34,280],287),([1,2,6,9,30],32),([1,3,6,6,27],30),([2,3,6,10,45],48),([2,8,8,12,80],85),([7,9,9,10,132],143)]
for w,q in sols:
    pre=w[:-1]; t=w[-1]
    al,be,ga,de=T_of(pre); p=1
    for x in pre: p*=x
    e=al*de+be*ga; th=F(2*be*de,t)
    assert q*th*(th+e)==e*e-p*p
    lam=(th*th-p*p)/(th+e)
    print(w,q,'theta',th,'p',p,'theta/p',th/p,'lambda',lam,'lam/p',lam/p, 'e',e)

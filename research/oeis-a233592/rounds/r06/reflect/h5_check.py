import sys
sys.path.insert(0,'../gen2')
from tree import run
from fractions import Fraction as F
from math import gcd, isqrt
from sympy import factorint
def smp(n):
    a=1
    for p,e in factorint(n).items(): a*=p**((e+1)//2)
    return a
res=run(150,4)
same=diff=0;ex=[]
for (q,dd,digs,xn,yn,R,c0,u0) in res:
    if dd<2: continue
    pstar=R.numerator//gcd(R.numerator,c0)
    # rational part X of x_1: x_1 = a/(r-a) => X=a^2/g; with a/sqrt k = R/S: k = a^2 D/R^2, g=k-a^2 => X = a^2/g = R^2/(D-R^2)
    D=q*q+4*q
    X=F(R*R)/(D-R*R)
    amin=smp(X.numerator)
    if amin==pstar: same+=1
    else: diff+=1; ex.append((q,digs,pstar,amin))
print('p* == a_min(X) :',same,'differ',diff,ex[:5])

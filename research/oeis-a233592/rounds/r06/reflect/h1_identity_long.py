import json, sys
from fractions import Fraction as F
from math import gcd
def mats(I):
    # [[1,0],[1,1]] * prod K_d, K_d=[[d,d],[1,0]]
    M=[[1,0],[0,1]]
    for d in I:
        M=[[M[0][0]*d+M[0][1], M[0][0]*d],[M[1][0]*d+M[1][1], M[1][0]*d]]
    X,Y=M[0]; P=M[0][0]+M[1][0]; Q=M[0][1]+M[1][1]
    return X,Y,P,Q
def sqfree(n):
    from sympy import factorint
    return all(e==1 for e in factorint(n).values())
for L in (7,8,9,10):
    d=json.load(open(f'../../r05/D-lowerbound-data/data-{L}.json'))
    recs=d['lengths'][str(L)]['records']
    tot=idok=idbad=divok=divbad=0; ex=[]
    for r in recs:
        dig=r['digits']; a=r['a_min']; j=r['j']; u=r['u']; z=r['z']; H=r['H']
        if L%2: I=dig[0:L-2]; Hh=j; Bv=0; v=u
        else: I=dig[1:L-2]; Hh=a; Bv=dig[0]; v=1
        assert Hh==H
        s=dig[L-2]
        X,Y,P,Q=mats(I)
        p=1
        for x in I: p*=x
        assert F(Hh*p,P)==z, (dig,z,F(Hh*p,P))
        lam=Hh*(Bv+F(X,P)); S=s*P+Q
        Nv=lam*(lam*S+2*z)/S
        target = F(a*a,u) if L%2 else (j*j*u)*Bv*Bv
        tot+=1
        if Nv==target: idok+=1
        else:
            idbad+=1
            if len(ex)<5: ex.append((dig,a,j,u,z,Nv,target))
        dd=I[1]
        if z%dd==0: divok+=1
        else:
            divbad+=1
            if len(ex)<10: ex.append(('div',dig,z,dd))
    print(L,'tot',tot,'identity ok',idok,'bad',idbad,'d|z ok',divok,'bad',divbad)
    for e in ex[:10]: print(e)

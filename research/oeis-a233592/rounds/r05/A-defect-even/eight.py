"""Length-eight candidates before b1, s are chosen."""
from math import gcd
from sys import argv
from collections import Counter
from sympy import divisors
from verify import matrix

def search(A,B):
    C=Counter()
    hits=[]
    for a in range(2,A+1):
        for z in range(max(1,a-4),a):
            for c in range(a+1,min(B,5*a//(a-z))+1):
                for d in range(c,B+1):
                    F=c*d+c+d
                    if z*F>=a*c*d:continue
                    for m in map(int,divisors(z*(F//gcd(F,a*c*d)))):
                        if m<d or m>B: continue
                        if z*F*(m+1)>=a*c*d*m:continue
                        for e in range(d,m+1):
                            P=e*F+d*(c+1)
                            den=a*c*d*e*m-z*(P*m+e*F)
                            if den<=0:continue
                            g,r=divmod(z*m*P,den)
                            if r or g<m:continue
                            C['m']+=1
                            G=m*g+m+g
                            if z*(G//gcd(m,g))%d: continue
                            C['d']+=1
                            if z*((c+1)//gcd(c+1,a))*(g+1)%e:continue
                            C['e']+=1
                            if z*(P//gcd(P,a*c*d*e))%g:continue
                            C['g']+=1
                            Y=e*G+m*(g+1)
                            if z*(Y//gcd(Y,g*(e*(m+1)+m)))%c:continue
                            C['c']+=1
                            w=(a,1,c,d,e,m,g)
                            for i in range(2,7):
                                p,q,r,s=matrix(w[:i])
                                _,_,y,y0=matrix(w[i:])
                                assert z*(s//gcd(s,p*s-q*r))*(y//gcd(y,y0))%w[i]==0
                            for b in range(a+1,c+1):
                                T=g*P*m+P*m+g*e*F
                                H=b*T
                                V=c*(d*Y+e*G)
                                assert z*T==a*c*d*e*m*g
                                assert matrix((1,b,c,d,e,m,g))[::2]==(H+V,H)
                                if z%gcd(a,H,b*m*P):continue
                                C['gcd']+=1
                                h=H//gcd(a*(H+V),H)
                                if 2*z*(a+1)*h*h<=g*H+b*g*(m*P+e*F):continue
                                C['den']+=1
                                if len(hits)<10:hits.append((a,z,b,c,d,e,m,g,h))
    print(C,hits)
if __name__=='__main__':search(*map(int,argv[1:]))

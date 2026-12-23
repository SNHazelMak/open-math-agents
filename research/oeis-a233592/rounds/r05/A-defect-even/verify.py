"""Check necessary conditions on integral proxies of distinguished words.

Build the H1 matrix itself. Scale b0 until k is integral, but never
assume b0 <= b1 on these proxies.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd,prod
from sympy import factorint

def matrix(word):
    P,Q,R,S=1,0,0,1
    for b in word:
        P,Q,R,S=b*P+Q,b*P,b*R+S,b*R
    return P,Q,R,S

def run(L,cap,last):
    records=cuts=negative=0
    for prefix in combinations_with_replacement(range(1,cap+1),L-2):
        for s in range(prefix[-1],last+1):
            word=prefix+(s,)
            A,U,G,V=matrix((1,)+word)
            delta=A*V-G*U
            t,rem=divmod(2*U*V,delta)
            if rem:continue
            q,rem=divmod(2*A*G*t,A*V+G*U+delta)
            if rem or t<s or t>=q:continue
            records+=1
            rho=F(A*(A*t+2*U),G*(G*t+2*V))
            a=prod(int(p)**((int(r)+1)//2) for p,r in factorint(rho.denominator).items())
            k=a*a*rho
            assert k.denominator==1
            k=int(k)
            Gamma=V//s
            B=prefix[0]
            z,rem=divmod(a*prod(prefix),Gamma)
            assert not rem and z>0 and z<a
            assert k*G*G==(a*A)**2-z*z and z%gcd(a,G)==z%gcd(a,B)==0
            E=G-s*Gamma
            if gcd(a,z)==1:assert gcd(a,k*G*E)==1
            M=F(a*(U//s),Gamma)
            n,h=M.as_integer_ratio()
            D=k*h*h-n*n
            assert D>0 and 4*k%D==2*z*n%D==0
            assert D*(prefix[-1]*Gamma+E)<=2*z*n*h
            assert (D+2*n*n)%(a//gcd(a,z))==0
            assert D*G==2*z*n*h and q*D==4*n*n
            if a<=B:raise AssertionError("H1 candidate")
            if L>=6:
                m,j=prefix[-2:]
                assert z%gcd(m,j)==0
                for b,r in ((m,2),(j,0)):
                    assert (F(E,Gamma)-s-r).numerator%(b//gcd(b,z))==0
            if L==8:
                _,c,d,e,m,j=prefix
                FF=c*d+c+d
                KK=m*j+m+j
                assert z*(KK//gcd(m,j))%d==0
                assert z*(FF//gcd(FF,a*c*d))%m==0
                assert z%gcd(m,d)==0
                for p in factorint(m//gcd(m,z)):
                    def val(t):
                        r=0
                        while t%p==0:t//=p;r+=1
                        return r
                    assert val(c)==val(d) and val(a*c*e*j*(s+1))==val(z)
            if L==6:
                _,c,d,e=prefix
                u,v=F(z*(e+1),c*e).as_integer_ratio()
                H=F(c*d*e,z*v)
                J=F(d*(c+1),v)
                assert J.denominator==1 and u*J==a*d-z
                l=gcd(a,z)
                r=H*J/d
                assert (l*r).denominator==(l*H).denominator==1
                nn=a*(B+1)*v-u
                W=a*(s+1)*H-J
                R=k*(B*v)**2-nn*nn
                assert R*W==2*z*nn
                T=2*z*(B+1)*(c+1)-R*r*(s+1)
                assert T==2*z-(2*z*z+R*J*J)/(a*d)
                assert z%d==0
            for i in range(2,L-1):
                cuts+=1
                P,Q,R,S=matrix((a,)+word[:i-1])
                det=abs(P*S-Q*R)
                X,_,Y,_=matrix(word[i-1:-1])
                X1,_,Y1,_=matrix(word[i-1:])
                N=prod(word[i-1:-1])
                b=word[i-1]
                assert (z*(S//gcd(S,det))*(Y//gcd(Y,Y1)))%b==0
                sig=(X1*Y-X*Y1)//N
                assert abs(sig)==1 and (M*R-P)*N==-sig*z*Y
                assert G*Y==Gamma*Y1+sig*R*N
                # Stronger equality in the negative-valuation case.
                gram=Gamma//h
                assert (1-F(2*Gamma*Y1,G*Y)).numerator%(N//gcd(N,z*Y))==0
                for p in factorint(N//gcd(N,z*Y)):
                    negative+=1
                    def val(r):
                        t=0
                        while r%p==0:t+=1;r//=p
                        return t
                    assert val(gram*Y1)==val(z*Y)
    print(L,cap,last,'words',records,'cuts',cuts,'negative cases',negative)

if __name__=='__main__':
    for box in ((4,18,45),(6,10,30),(8,7,20),(10,5,15),(12,4,12)):
        run(*box)
    w=(3,4,4,6,32,34,559)
    A,_,Gamma,E=matrix(w)
    assert (A,Gamma,E)==(316791936,87579648,87427600)
    z=prod(w)//Gamma
    assert z==2 and prod(w)==z*Gamma
    for i,K in enumerate((323104,19599,2800,17,559),2):
        P,Q,R,S=matrix(w[:i])
        _,_,Y,Y0=matrix(w[i:])
        assert K==(S//gcd(S,P*S-Q*R))*(Y//gcd(Y,Y0))
        assert z*K%w[i]==0
    n,h=F(A,Gamma).as_integer_ratio()
    assert (n,h)==(274993,76024) and 13*h*h<n*n<14*h*h
    assert 14*h*h-n*n==5293930015
    assert F(2*z*n*h,w[-1]*Gamma+E)==F(549986,322559)

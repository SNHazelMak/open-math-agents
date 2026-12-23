"""Exact auxiliary checks. Run py -X utf8 -B check.py from this directory."""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path

import sympy as sp


ROUNDS = Path(__file__).resolve().parents[3]


def crossed():
    records = ROUNDS / "r01" / "B-chain" / "bs_L5_50.txt"
    cnt = Counter()
    for line in records.read_text().splitlines():
        if not line.startswith("("):
            continue
        (p,m,v,d,t),q,power,a = literal_eval(line)
        A0,B0,C0,D0 = 1,0,0,1
        for i in (a,p,m,v,d):
            A0,B0,C0,D0 = A0*i+B0,A0*i,C0*i+D0,C0*i
        k, rem = divmod(A0*(A0*t+2*B0),C0*(C0*t+2*D0))
        assert rem == 0
        assert q*((A0*D0+B0*C0)*t+2*B0*D0) == 2*A0*C0*t*t
        r = F(k,q*(q+4))
        j,f = isqrt(r.numerator),isqrt(r.denominator)
        assert r == F(j*j,f*f)
        u = k//(j*j)
        assert k == j*j*u and q*(q+4) == f*f*u
        g,z,l = q-t,q-t+1,m+1
        U,V = (p+1)*l-1,v*l+m
        T = v*U+m*(p+1)
        A,C = d*T+v*U,d*V+v*l
        assert (A0,B0,C0,D0)==(a*A,a*d*T,p*C,p*d*V)
        X,X1 = F(p*q*j,f),F(p*(q+4)*j,f)
        assert X*X1 == k*p*p
        assert X*(C*t+2*d*V)==a*A*t and X1*C*t==a*(A*t+2*d*T)
        assert (a*(p+1)-X)*(C*t+2*d*V)==a*((d+1)*v*t+2*d*(p+1)*V)
        assert a*q*d*T==X*((t-g)*d*V+2*t*v*l)
        K = F(v*(t-d*z),d)
        D = m*z-l*K
        R = (p+1)*D+K
        assert 2*a*R == (q+2)*a*T-p*V*f*j*u
        assert 2*p*j*D == (q+2)*p*j*V-f*a*T
        assert 2*a*U % K.denominator == 2*p*j*l % K.denominator == 0
        assert V+D and V-D and X*(V+D)==a*(T-R) and X1*(V-D)==a*(T+R)
        assert (D==0) == (power==2)
        cnt[power]+=1
    print("C1-C2, by exponent:",cnt)
    assert cnt == {2:24,3:1}


def offset_algebra():
    e,E,z,A,U,J,b,n,w = sp.symbols("e E z A U J b n w")
    C = (A*z-n)/(e*U)
    j = C*J
    L = (A+j)/n
    R = (j*z+2*n)/A
    V = e*U+J*z
    b = e*w/n-j-2*A
    p = (b*z*z+n*R)/(2*n*e)-1
    N = A*e*(p+1)-n
    r = (A*b*z/J+n*C)/V
    rho = (A+j)*r-C*A*b/J
    f = e*U*R-J*z*z
    c = (w*f-4*n*n*U)/(n*n*J)
    for v in (C*V-n*(L*z-1), 2*n*N-J*r*V*z,
              n*n*(2*N*(L*z-1)/(j*z))-r*V**2, rho*z-n*(r+C**2),
              A*f-n*(2*e*U-J*z),C*f-n*(2*z-R),b*f-n*J*(R+c*e),
              2*f*p-U*R*R-c*J*z*z+2*f):
        assert not sp.cancel(v)
    x,t,f,c = sp.symbols("x t f c")
    r = x**2+f*t
    P = r*r+c*x*x-2*f*t
    a = 2*(2-x)/(f*t)
    p = P/(2*f*t)
    N = a*(p+1)-2
    k = (N*N+4*N*x/(1+x))/(p*p)
    N1 = (2-x)*P+2*f*t*(2-x-f*t)
    G = 4*(N1*(N1*(1+x)+4*f*f*t*t*x)-((2-x)*P)**2*(1+x))/(f*t)
    assert not sp.cancel(t*(k-a*a)-G/(f*(1+x)*P*P))
    for c,(lo,hi) in enumerate([(12910,13350),(11720,12040),(10760,10940)]):
        x,y=F(lo,10000),F(hi,10000)
        assert x**4+c*x*x+F(1,1000) < 4*(2-x)
        assert y**4+c*y*y > 2*(2+y-y*y)
    x=F(1415,1000)
    assert x**4-x*x+F(1,1000)<4*(2-x)
    print("D1-D5 algebra and endpoints: OK")


def small_e(limit=10000):
    count = Counter()
    for e in range(1,limit):
        for Z in range(e+1,isqrt(2*e*e+e)+1):
            # 0 < f < 28 and f + Z^2 = 0 (mod e).
            for f in range(e-Z*Z%e,28,e):
                if f>=28 or 2*(2*e-Z)%f:
                    continue
                A = 2*(2*e-Z)//f
                R = (Z*Z+f)//e
                j,rem = divmod(2*(2*Z-R),f)
                if rem or j<=A or (j+A)%2:
                    continue
                L = (j+A)//2
                a,m = e*A,e*L-1
                if a<2 or gcd(A,L)>1 or L*Z*Z>=2*e*e*L+2*e:
                    continue
                for fw in range(4,28,4):
                    if fw%f:
                        continue
                    c=fw//4-4
                    b,rem=divmod(2*(R+c*e),f)
                    if rem or b*e<2*m or b*Z%2 or b*e%2:
                        continue
                    p,rem=divmod(R*R+c*Z*Z-2*f,2*f)
                    if rem or not a<p<=m:
                        continue
                    count["ordered"]+=1
                    assert 4*e*(p+1)==b*Z*Z+2*R and A*Z-e*j==2
                    if (A*b*Z+2*j)%(e+Z):
                        continue
                    count["cut"]+=1
                    N=a*(p+1)-2
                    if (N*N*(e+Z)+4*N*Z)%(p*p*(e+Z))==0:
                        count["integral"]+=1
    print("D6, e <",limit,count)
    assert count["integral"]==0


def contacts():
    # r07's exact C8 generator, split by q parity before digit reconstruction.
    src = run_path(str(ROUNDS/"r07"/"test1"/"fibres.py"))
    divisors, candidates = src["divisors"],src["candidates"]
    bound = 1000
    count = Counter()
    for J in range(2,bound):
        for D in range(1,J+1):
            factors = None
            for c in divisors(gcd(J*J-1,D)):
                u,l=(J*J-1)//c,D//c
                if gcd(u,l)>1 or J*l>=bound:
                    continue
                for s in divisors(u+l):
                    if not J*l<s<=bound:
                        continue
                    count["shapes"]+=1
                    w=(u+l)//s
                    if factors is None:
                        factors=divisors(abs(J*J*(J*J-2)**2-(J*J+D)**2))
                    for r in set(candidates(J,D,s,c,factors)):
                        B,H=J+s*r,J*w+r*u
                        if gcd(H,w)>1 or w>=H:
                            continue
                        z=J*B+D
                        K=B*H-w
                        t,rem=divmod(K*s,l)
                        q=t+z-1
                        if rem or q*D!=(z-1)**2-(J-B)**2:
                            continue
                        G=gcd(K,z*z-J*J)
                        if s*G<=l*z:
                            continue
                        count["odd" if q%2 else "even"]+=1
                        B0 = (q+2)*J-B
                        for y in range(s*G*H//(l*z*(H+1))+1,(s*G-1)//(l*z)+1):
                            d=K//G*y
                            if d<H:
                                continue
                            count["d"]+=1
                            A0,rem=divmod((t-d*z)*B0+d*J,t)
                            assert not rem
                            if A0%2 and A0>1:
                                count["rows"]+=1
    print("r07 integral-row contacts:",count)
    assert count["even"]+count["odd"]==4799 and not count["rows"]


if __name__ == "__main__":
    crossed()
    offset_algebra()
    small_e()
    contacts()
    prior = run_path(str(Path(__file__).resolve().parents[1]/"s1"/"check.py"))
    prior["algebra"]()
    prior["small_box"]()

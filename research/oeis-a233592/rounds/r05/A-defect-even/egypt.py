from fractions import Fraction as F
from math import gcd
from sys import argv
def triples(a,f):
    z=a-f
    for c in range(a+1,3*a//f+1):
        den=f*c-z
        for d in range(max(c,z*c//den+1),z*(2*c+1)//den+1):
            P=den*d-z*c
            e,r=divmod(z*d*(c+1),P)
            if not r:
                yield c,d,e
def scan(lo,hi):
    maxvals=[(0,()) for _ in range(4)]
    counters=[0]*6
    for a in range(lo,hi+1):
        for f in (1,2):
            z=a-f
            if z<=0:continue
            for c,d,e in triples(a,f):
                counters[0]+=1
                y=F(z*(e+1),c*e)
                assert y==f-F(z,d)-F(z,e)
                v=y.denominator
                key=(a,f,c,d,e,y)
                V=c*d*e+c*e+c*d
                R=V+d*(e+1)
                J=e*(c*d+c+d)
                assert z*R==a*c*d*e and J+d*(c+1)==R
                ratio=F(2*a*z*c*v*v,e*R)
                maxvals[0]=max(maxvals[0],(ratio,key))
                if gcd(a,J)>f or f%gcd(a,J)!=0:continue
                counters[1]+=1
                maxvals[1]=max(maxvals[1],(ratio,key))
                if ratio*(a+1)<=a:continue
                counters[2]+=1
                Y=a-y
                for B in range(a+1,c+1):
                    if f%gcd(a,B*J):continue
                    M=a+Y/B
                    n,h=M.numerator,M.denominator
                    H=F(2*z*n*h,B*(e*R+J))
                    if H<1: continue
                    counters[3]+=1
                    maxvals[2]=max(maxvals[2],(H,key+(B,)))
                    D=(-n*n)%(h*h)
                    if not 1<=D<=H:continue
                    counters[4]+=1
                    maxvals[3]=max(maxvals[3],(H,key+(B,D)))
                    if 4*((n*n+D)//(h*h))%D==0: counters[5]+=1
    print(counters,maxvals)
if __name__=='__main__':scan(*map(int,argv[1:]))

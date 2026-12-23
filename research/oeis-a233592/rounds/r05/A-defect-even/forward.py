"""Exact forward scan for the defect condition alone (no tail needed)."""
from math import gcd, isqrt
from collections import Counter
from sys import argv

def scan(lo, hi, last):
    counts=Counter()
    hits=[]
    for a in range(lo,hi+1):
        for g in range(1,2*a+1):
            if 2*a*a%g==0: continue
            counts['k']+=1
            k=a*a+g
            x,y,d=a*a,a,g
            C0,C1,P=0,1,1
            prev=a
            word=[]
            for i in range(1,last-1):
                b=(x+isqrt(k*y*y))//d
                # f < a(1-1/r_i)+a(last-1-i)/b in later prefixes
                if (a*P-(a-1)*C1)*b>=a*(last-1-i)*C1:break
                word.append(b)
                C0,C1,P=C1,b*C1+prev*C0,P*b
                if i>=4 and i%2==0:
                    counts[i+2]+=1
                    if a*P%C1==0:
                        f=a-a*P//C1
                        hits.append((i+2,k,a,g,f,tuple(word)))
                        counts['hit',i+2]+=1
                e=x-b*d
                x,y,d=-b*d*e,b*d*y,k*y*y-e*e
                u=gcd(x,y,d)
                x,y,d=x//u,y//u,d//u
                prev=b
    print('counts',counts)
    print('hits',hits[:50])
if __name__=='__main__':
    scan(*map(int,argv[1:]))

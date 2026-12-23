"""Does den(theta) introduce primes outside 2j?"""
import math

def isqrt(n):
    return int(math.isqrt(n))

def gcd3(a,b,c):
    return math.gcd(math.gcd(abs(a),abs(b)),abs(c))

def sqfree(n):
    c,u,p=1,n,2
    while p*p<=u:
        if u%p==0:
            e=0
            while u%p==0:
                u//=p; e+=1
            c *= p**(e//2)
            if e%2: u*=p
        p += 1 if p==2 else 2
    return c,u

def bad_primes(k, steps=12):
    # x = (A + B sqrt(k))/C, theta = B/C
    A,B,C=0,1,1
    a=isqrt(k)
    if a*a==k: return []
    j = sqfree(k)[0]  # k = j^2 * u? wait sqfree returns (c,u) with k=c^2*u, so j_field = c
    # For theta = B/C, primes of den outside 2*j_field
    jfield = sqfree(k)[0]
    allowed = 2 * jfield
    bads=[]
    bprev=0
    for i in range(steps):
        if C<0:
            A,B,C=-A,-B,-C
        s=isqrt(B*B*k)
        b=(A+s)//C
        def ok(m):
            left=m*C-A; right=(m+1)*C-A
            return (left<0 or left*left<=B*B*k) and (right>0 and right*right>B*B*k)
        if not ok(b):
            if ok(b+1): b+=1
            elif ok(b-1): b-=1
            else: break
        if b<bprev or b>10**12: break
        # theta = B/C in lowest terms
        g=math.gcd(abs(B),abs(C))
        den=abs(C)//g
        # remove factors of allowed
        m=den
        aa=allowed
        while aa>1 and m>1:
            g2=math.gcd(m, aa)
            if g2==1: break
            while m%g2==0:
                m//=g2
            aa//=g2
            # this is messy if g2 doesn't exhaust. simpler:
        # factor den and see primes not dividing allowed
        m=den
        p=2
        while p*p<=m:
            if m%p==0:
                if allowed%p!=0:
                    bads.append((k,i,p,den,b))
                    return bads
                while m%p==0: m//=p
            p+=1 if p==2 else 2
        if m>1 and allowed%m!=0:
            bads.append((k,i,m,den,b))
            return bads
        F=b*C-A
        denN=B*B*k-F*F
        if denN==0: break
        nA,nB,nC=b*C*F,b*C*B,denN
        g3=gcd3(nA,nB,nC)
        A,B,C=nA//g3,nB//g3,nC//g3
        bprev=b
    return bads

found=[]
for k in range(2,1500):
    if isqrt(k)**2==k: continue
    r=bad_primes(k)
    if r:
        found.append(r[0])
        if len(found)>=8: break
print("new den primes", len(found), found[:8])

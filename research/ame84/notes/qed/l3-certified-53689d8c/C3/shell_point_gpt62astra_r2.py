"""C2 at H=R^4, computed by exact Gaussian-monomial determinants."""
from math import prod

def letters(w,k):return [(w>>(2*j))&3 for j in range(k)]
def pack(z):return sum(x<<(2*j) for j,x in enumerate(z))
def perm(fn,n=256):return tuple((fn(i),0) for i in range(n))
def mul(A,B):return tuple((A[k][0],(l+A[k][1])%4) for k,l in B)
def star(A):
    B=[None]*len(A)
    for i,(j,t) in enumerate(A):B[j]=i,(-t)%4
    return tuple(B)
def conj(A):return tuple((j,(-t)%4) for j,t in A)
def twist(w):
    a,b,c,d=letters(w,4)
    return pack([d^2,a,b,c])
def half(w):
    a,b=letters(w,2);return pack([b^2,a])

def detsq(A):
    unseen=set(range(len(A))); factors=[]
    while unseen:
        j=next(iter(unseen)); t=0;z=0
        while j in unseen:
            unseen.remove(j);k,e=A[j];t+=e;z+=1;j=k
        factors.append((0,2,4,2)[(t+2*z)%4])
    return prod(factors)

def main():
    R=perm(twist);I=perm(lambda x:x);J=perm(lambda w:pack(letters(w,4)[::-1]))
    f=list(range(16));u,v=0,1
    for _ in range(4):f[u],f[v]=v,u;u,v=half(u),half(v)
    e={}
    for u in range(16):
        if u not in e:
            for t in range(4):e[u]=t;u=half(u)
    U0=[]
    for w in range(256):
        a,b,c,d=letters(w,4);u,v=pack([a,c]),pack([b,d])
        a,c=letters(f[u],2);b,d=letters(f[v],2)
        U0.append((pack([a,b,c,d]),(e[u]+e[v])%4))
    R4=mul(mul(R,R),mul(R,R));V=tuple((j,1) for j,_ in R4);U=mul(U0,V)
    assert mul(R4,R4)==I and all(i!=j for i,(j,_) in enumerate(R4))
    assert mul(star(U0),U)==V
    a=detsq(V);print("baseline |det(I+V)|^2: 2^",a.bit_length()-1,sep="")
    assert a==2**256
    for name,g in [('S^k',U),('S^k F',mul(mul(J,conj(U)),J))]:
        ans=[]
        for k in range(8):
            q=detsq(mul(star(U0),g));ans.append(q);g=mul(R,g)
        print(name,[('0' if not x else f'2^{x.bit_length()-1}') for x in ans])
        assert all(x==0 or x==1<<(x.bit_length()-1) for x in ans)
        assert max(ans)<=a
    print("All 16 exact C2 comparisons hold.")

if __name__=="__main__":main()

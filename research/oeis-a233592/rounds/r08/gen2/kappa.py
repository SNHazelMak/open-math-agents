# Content kappa(w) of pulled-back norm form Q o adj(W), Q=X^2-qXY-qY^2, W = word matrix of (b_1..b_L).
# Test conjectural bound: kappa | 4 * prod_i gcd(b_i,b_{i+1}) * gcd(b_L,q)   (Hecke backtracking only at shared primes)
import random
from math import gcd
def word_matrix(w):
    A,B,C,D=1,0,0,1
    for b in w:
        A,B,C,D = A*b+B, A*b, C*b+D, C*b
    return A,B,C,D
def kappa(w,q):
    A,B,C,D=word_matrix(w)
    # Q(D X - B Y, -C X + A Y)
    def Q(x,y): return x*x-q*x*y-q*y*y
    a=Q(D,-C); c=Q(-B,A); b=Q(D-B,A-C)-a-c
    return gcd(gcd(a,b),c)
random.seed(1)
fails=0; tot=0; worst=0; ex=[]
for trial in range(200000):
    L=random.randint(2,6)
    w=sorted(random.randint(1,40) for _ in range(L))
    q=random.randint(w[-1]+1,w[-1]+60)
    k=kappa(w,q)
    bound=4*gcd(w[-1],q)
    for i in range(L-1): bound*=gcd(w[i],w[i+1])
    tot+=1
    if bound%k!=0:
        fails+=1
        if len(ex)<8: ex.append((w,q,k,bound))
print('tot',tot,'fails',fails); print(ex)

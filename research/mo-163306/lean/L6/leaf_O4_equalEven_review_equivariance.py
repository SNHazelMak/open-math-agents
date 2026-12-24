import random, itertools, sys
from itertools import product
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def bit(z,i): return (z>>i)&1
# ---- part 1: verify parametrization (2) of t-equivariant theta, U=F2^k, alpha=bit0,u=bit1
def tJ(r): # rows coords (l,m,s) bits 0,1,2 ; t: l->l, m->m+l, s->s
    l,m,s=bit(r,0),bit(r,1),bit(r,2); return (l^m)|(m<<1)|(s<<2)
def tB(c): # cols (y,x,v): v->v+y
    y,x,v=bit(c,0),bit(c,1),bit(c,2); return (y^v)|(x<<1)|(v<<2)
def tU(z): return z ^ bit(z,1)
def ev(th,r,c):
    out=0
    for i in range(3):
        if bit(r,i):
            for j in range(3):
                if bit(c,j): out^=th[i][j]
    return out
def equiv(th):
    return all(ev(th,tJ(r),tB(c))==tU(ev(th,r,c)) for r in range(8) for c in range(8))
def param(L,S,X,M,e):
    a,d,b=bit(L,1),bit(S,1),bit(X,1); c=bit(M,1)^a
    return ((a,b,L),(L^c,X,M),(d,e,S))
k=2
sols=set()
for ent in product(range(1<<k),repeat=9):
    th=(ent[0:3],ent[3:6],ent[6:9])
    if equiv(th): sols.add(th)
par=set(param(L,S,X,M,e) for L,S,X,M in product(range(1<<k),repeat=4) for e in (0,1))
print("k=2 equivariant:",len(sols),"param:",len(par),"equal:",sols==par)
# random check for k=4: params all equivariant; and linear dimension count
k=4
assert all(equiv(param(*[random.randrange(16) for _ in range(4)],random.randrange(2))) for _ in range(2000))
# dimension count of equivariant space for k=4 via gaussian elimination over 36 bits
def basis_vec(i):
    ent=[0]*9; ent[i//k]=1<<(i%k); return ent
cons=[]
N=9*k
# linear map th -> list of differences; build matrix columns
cols=[]
for i in range(N):
    ent=basis_vec(i); th=(ent[0:3],ent[3:6],ent[6:9])
    v=0;pos=0
    for r in range(8):
        for c in range(8):
            v|=(ev(th,tJ(r),tB(c))^tU(ev(th,r,c)))<<pos; pos+=k
    cols.append(v)
# rank of cols
def rk(vs):
    piv={};r=0
    for v in vs:
        while v:
            h=v.bit_length()-1
            if h in piv: v^=piv[h]
            else: piv[h]=v; r+=1; break
    return r
print("k=4 nullity:",N-rk(cols),"param dim:",4*k+1)

# Loc2 verifier: independent exact-rational checks of Sato's algebra and theta.
# Table typed from the scanned pages 33-34 of Sato, Tohoku Math. J. 23 (1971).
from fractions import Fraction as F
import itertools, sys

n = 41  # 0:s0(h) 1:s1 2:s2 ; 3..40 : x1..x38
X = lambda k: k + 2
R = [
 (1,2,{5:1}),(1,3,{6:1}),(1,4,{7:1}),(2,3,{7:1,5:-1}),(2,4,{8:1}),(3,4,{5:1}),
 (1,6,{9:1}),(1,7,{10:1}),(1,8,{11:1}),(2,6,{10:1}),(2,7,{11:1}),(2,8,{12:1}),
 (3,6,{13:1}),(3,7,{14:1}),(3,8,{15:1}),(4,6,{14:1}),(4,7,{15:1}),(4,8,{16:1}),
 (1,9,{17:1}),(1,10,{18:1}),(1,11,{19:1}),(1,12,{20:1}),(2,9,{18:1}),(2,10,{19:1}),
 (2,11,{20:1}),(2,12,{21:1}),(3,13,{34:60}),(3,14,{35:30}),(3,15,{36:20}),(3,16,{37:15}),
 (4,13,{35:30}),(4,14,{36:20}),(4,15,{37:15}),(4,16,{38:12}),
]
for a in range(5):
    R.append((1,17+a,{22+a:1})); R.append((2,17+a,{23+a:1}))
    R.append((3,17+a,{28+a:1})); R.append((4,17+a,{29+a:1}))
for r,s in enumerate([6,7,8]):
    for a in range(4): R.append((s,9+a,{28+r+a:-1}))
for a in range(5): R.append((1,29+a,{34+a:1}))
for a,c in enumerate([-5,-2,-1,F(-1,2),F(-1,5)]): R.append((2,28+a,{34+a:c}))
for a in range(5): R.append((3,23+a,{34+a:-1}))
for a,c in enumerate([5,2,1,F(1,2),F(1,5)]): R.append((4,22+a,{34+a:c}))
for a in range(4): R.append((6,18+a,{34+a:2}))
R += [(7,17,{34:-4}),(7,18,{35:-1}),(7,20,{37:F(1,2)}),(7,21,{38:F(4,5)}),
      (8,17,{35:-4}),(8,18,{36:-2}),(8,19,{37:-1}),(8,20,{38:F(-2,5)}),
      (9,10,{34:-3}),(9,11,{35:-3}),(9,12,{36:-3}),(10,11,{36:-1}),
      (10,12,{37:F(-3,2)}),(11,12,{38:F(-3,5)})]
assert len(R) == 6+12+16+32+38, len(R)
T = [[dict() for _ in range(n)] for _ in range(n)]
seen=set()
for i,j,d in R:
    assert (i,j) not in seen; seen.add((i,j))
    T[X(i)][X(j)] = {X(k):F(c) for k,c in d.items()}
    T[X(j)][X(i)] = {X(k):-F(c) for k,c in d.items()}

def vec(d):
    v=[F(0)]*n
    for k,c in d.items(): v[k]+=c
    return v
def br(u,v):
    z=[F(0)]*n
    for i,a in enumerate(u):
        if a==0: continue
        for j,b in enumerate(v):
            if b==0: continue
            for k,c in T[i][j].items(): z[k]+=a*b*c
    return z
E=[vec({k:1}) for k in range(n)]
add=lambda u,v:[a+b for a,b in zip(u,v)]
sc=lambda c,u:[c*a for a in u]

# generation chain: for x_k (k>=5) use the first single-term table entry with smaller indices
chain={}
for i,j,d in R:
    if len(d)==1:
        (k,c),=d.items()
        if k>=5 and k not in chain and max(i,j)<k: chain[k]=(i,j,F(c))
assert sorted(chain)==list(range(5,39)), sorted(set(range(5,39))-set(chain))

def extend_der(im):  # im: images of x1..x4 (vectors)
    D={X(1):im[0],X(2):im[1],X(3):im[2],X(4):im[3]}
    for k in range(5,39):
        i,j,c=chain[k]
        D[X(k)]=sc(1/c,add(br(D[X(i)],E[X(j)]),br(E[X(i)],D[X(j)])))
    return D
def extend_hom(im):
    D={X(1):im[0],X(2):im[1],X(3):im[2],X(4):im[3]}
    for k in range(5,39):
        i,j,c=chain[k]
        D[X(k)]=sc(1/c,br(D[X(i)],D[X(j)]))
    return D
s0=extend_der([E[X(1)],sc(-1,E[X(2)]),E[X(3)],sc(-1,E[X(4)])])
s1=extend_der([E[X(2)],[F(0)]*n,E[X(4)],[F(0)]*n])
s2=extend_der([[F(0)]*n,E[X(1)],[F(0)]*n,E[X(3)]])
# sl2 brackets as commutators of Sato's endomorphisms on U: [s0,s1]=-2s1,[s0,s2]=2s2,[s1,s2]=-s0
T[0][1]={1:F(-2)};T[1][0]={1:F(2)};T[0][2]={2:F(2)};T[2][0]={2:F(-2)};T[1][2]={0:F(-1)};T[2][1]={0:F(1)}
for a,S in enumerate([s0,s1,s2]):
    for k in range(1,39):
        T[a][X(k)]={i:c for i,c in enumerate(S[X(k)]) if c!=0}
        T[X(k)][a]={i:-c for i,c in enumerate(S[X(k)]) if c!=0}
# Jacobi on all triples
bad=0
for i,j,k in itertools.combinations(range(n),3):
    a=add(add(br(E[i],br(E[j],E[k])),br(E[j],br(E[k],E[i]))),br(E[k],br(E[i],E[j])))
    if any(a): bad+=1
print("Jacobi failures (all 41-dim triples):",bad)
# ad matrices; centre; perfectness
def rank(rows,q=None):
    rows=[r[:] for r in rows]; rk=0; m=len(rows[0]) if rows else 0
    for c in range(m):
        p=next((r for r in range(rk,len(rows)) if rows[r][c]!=0),None)
        if p is None: continue
        rows[rk],rows[p]=rows[p],rows[rk]
        pv=rows[rk][c]
        for r in range(len(rows)):
            if r!=rk and rows[r][c]!=0:
                f=rows[r][c]/pv; rows[r]=[x-f*y for x,y in zip(rows[r],rows[rk])]
        rk+=1
    return rk
adrows=[ [br(E[i],E[j])[k] for j in range(n) for k in range(n)] for i in range(n)]
rad=rank(adrows); print("rank ad =",rad," dim Z =",n-rad)
print("x5 central:", all(not any(br(E[X(5)],E[j])) for j in range(n)))
der_rows=[br(E[i],E[j]) for i in range(n) for j in range(i+1,n)]
print("dim [M,M] =",rank(der_rows))

# theta
th_s={0:sc(-1,E[0]),1:sc(-1,E[2]),2:sc(-1,E[1])}  # h->-h, s1->-s2, s2->-s1
thN=extend_hom([sc(-1,E[X(2)]),E[X(1)],sc(-1,E[X(4)]),E[X(3)]])
TH=[None]*n
for k,v in th_s.items(): TH[k]=v
for k,v in thN.items(): TH[k]=v
def apply(Mcols,v):
    z=[F(0)]*n
    for i,a in enumerate(v):
        if a!=0: z=add(z,sc(a,Mcols[i]))
    return z
badh=sum(1 for i in range(n) for j in range(n) if apply(TH,br(E[i],E[j]))!=br(TH[i],TH[j]))
print("theta hom failures:",badh)
TH2=[apply(TH,TH[i]) for i in range(n)]
TH4=[apply(TH2,TH2[i]) for i in range(n)]
print("theta^2 = 1 on s:",all(TH2[i]==E[i] for i in range(3)),
      " theta^2 = -1 on N:",all(TH2[i]==sc(-1,E[i]) for i in range(3,n)),
      " theta^4 = 1:",all(TH4[i]==E[i] for i in range(n)))
dens=set(c.denominator for col in TH for c in col)
print("denominators in theta (Sato basis):",sorted(dens))
nums=set(abs(c.numerator) for col in TH for c in col if c!=0)
print("abs numerators in theta:",sorted(nums))
# s-action check: s1,s2 also bracket with sl2 elements; also check theta maps x5 -> ?
print("theta(x5) =",{k:str(c) for k,c in enumerate(TH[X(5)]) if c})
import pickle
pickle.dump({'T':[[{k:(c.numerator,c.denominator) for k,c in T[i][j].items()} for j in range(n)] for i in range(n)],
             'TH':[[(c.numerator,c.denominator) for c in col] for col in TH]},open('Loc2_v1_lie.pkl','wb'))

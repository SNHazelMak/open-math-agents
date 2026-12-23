# Loc2 ver2: independent rebuild from the compact table in Loc2_rev.md
from fractions import Fraction as F
import itertools, random
n=41  # 0:h 1:e 2:f ; 2+j : y_j (j=1..38)
Y=lambda j:2+j
T=[[dict() for _ in range(n)] for _ in range(n)]
def setb(a,b,d):
    for k,c in d.items():
        if c==0: continue
        assert k not in T[a][b], (a,b,k)
        T[a][b][k]=F(c); T[b][a][k]=-F(c)
rows=[]
def row(i,j,k,cs): rows.append((i,j,k,cs))
row(1,2,5,[1,1,1]); row(2,4,8,[1]); row(3,4,5,[1])
for b in (0,1):
    row(1+b,6,9+b,[1,1,1]); row(3+b,6,13+b,[1,1,1]); row(1+b,9,17+b,[1]*4)
    row(3+b,13,34+b,[60]*4); row(1+b,17,22+b,[1]*5); row(3+b,17,28+b,[1]*5)
for d in (0,1,2): row(6+d,9,28+d,[-1]*4)
row(1,29,34,[1,2,3,4,5]); row(2,28,34,[-5,-4,-3,-2,-1]); row(3,23,34,[-1,-2,-3,-4,-5])
row(4,22,34,[5,4,3,2,1]); row(6,18,34,[2,4,6,8]); row(7,17,34,[-4,-2,0,2,4])
row(8,17,35,[-8,-6,-4,-2]); row(9,10,34,[-3,-6,-9]); row(10,11,36,[-3,-6]); row(11,12,38,[-3])
chainsrc={}
for i,j,k,cs in rows:
    for r,c in enumerate(cs):
        if c!=0: setb(Y(i),Y(j+r),{Y(k+r):c})
        if c!=0 and max(i,j+r)<k+r and (k+r) not in chainsrc: chainsrc[k+r]=(i,j+r,F(c))
setb(Y(2),Y(3),{Y(7):1,Y(5):-1})
def br(u,v):
    z=[F(0)]*n
    for i,a in enumerate(u):
        if a==0: continue
        for j,b in enumerate(v):
            if b==0: continue
            for k,c in T[i][j].items(): z[k]+=a*b*c
    return z
E=[[F(int(k==i)) for k in range(n)] for i in range(n)]
# Levi action on generators: weights x1:1,x2:-1,x3:1,x4:-1; e: x2->x1, x4->x3 ; f: x1->x2, x3->x4
gen={Y(1):None,Y(2):None,Y(3):None,Y(4):None}
assert sorted(chainsrc)==list(range(5,39)), sorted(set(range(5,39))-set(chainsrc))
def extend(Dgen):
    D={}
    for g,v in Dgen.items(): D[g]=v
    for k in range(5,39):
        i,j,c=chainsrc[k]
        D[Y(k)]=[(a+b)/c for a,b in zip(br(D[Y(i)],E[Y(j)]),br(E[Y(i)],D[Y(j)]))]
    return D
def vec(d):
    v=[F(0)]*n
    for k,c in d.items(): v[k]+=c
    return v
Dh=extend({Y(1):vec({Y(1):1}),Y(2):vec({Y(2):-1}),Y(3):vec({Y(3):1}),Y(4):vec({Y(4):-1})})
De=extend({Y(1):vec({}),Y(2):vec({Y(1):1}),Y(3):vec({}),Y(4):vec({Y(3):1})})
Df=extend({Y(1):vec({Y(2):1}),Y(2):vec({}),Y(3):vec({Y(4):1}),Y(4):vec({})})
# check each is a derivation of N
def isder(D):
    bad=0
    for a in range(3,n):
        for b in range(a+1,n):
            lhs=[F(0)]*n
            for k,c in T[a][b].items(): lhs=[x+c*y for x,y in zip(lhs,D[k])]
            rhs=[x+y for x,y in zip(br(D[a],E[b]),br(E[a],D[b]))]
            if lhs!=rhs: bad+=1
    return bad
print("derivation failures h,e,f:",isder(Dh),isder(De),isder(Df))
for a in range(3,n):
    setb(0,a,{k:c for k,c in enumerate(Dh[a]) if c})
    setb(1,a,{k:c for k,c in enumerate(De[a]) if c})
    setb(2,a,{k:c for k,c in enumerate(Df[a]) if c})
setb(0,1,{1:2}); setb(0,2,{2:-2}); setb(1,2,{0:1})
jac=0
for a,b,c in itertools.combinations(range(n),3):
    s=[x+y+z for x,y,z in zip(br(E[a],br(E[b],E[c])),br(E[b],br(E[c],E[a])),br(E[c],br(E[a],E[b])))]
    if any(s): jac+=1
print("Jacobi failures:",jac)
# weights all integer and diagonal?
print("h diagonal:",all(all(Dh[a][k]==0 for k in range(n) if k!=a) for a in range(3,n)))
wts=[2*0]+[2,-2]+[Dh[a][a] for a in range(3,n)]
print("radical weights:",[int(w) for w in wts[3:]])
# ad matrices (column convention: ad_x[k][j] = coeff of e_k in [x,e_j])
def admat(x):
    return [[br(x,E[j])[k] for j in range(n)] for k in range(n)]
def mm(A,B): return [[sum((A[i][k]*B[k][j] for k in range(n) if A[i][k]),F(0)) for j in range(n)] for i in range(n)]
I=[[F(int(i==j)) for j in range(n)] for i in range(n)]
def expn(A):
    R=[r[:] for r in I]; P=[r[:] for r in I]; m=1
    while True:
        P=mm(P,A); 
        if not any(any(r) for r in P): return R
        P=[[x/m for x in r] for r in P]; m+=1
        R=[[x+y for x,y in zip(r,s)] for r,s in zip(R,P)]
adE=admat(E[1]); adF=admat(E[2])
Ee=expn(adE); Ef=expn([[-x for x in r] for r in adF])
Th=mm(Ee,mm(Ef,Ee))
def app(M,v): return [sum((M[i][j]*v[j] for j in range(n) if v[j]),F(0)) for i in range(n)]
print("theta h,e,f:",[{k:str(c) for k,c in enumerate(app(Th,E[i])) if c} for i in range(3)])
print("theta y1..y4:",[{k-2:str(c) for k,c in enumerate(app(Th,E[Y(i)])) if c} for i in range(1,5)])
hom=sum(1 for a in range(n) for b in range(a+1,n) if app(Th,br(E[a],E[b]))!=br(app(Th,E[a]),app(Th,E[b])))
print("theta hom failures:",hom)
Th2=mm(Th,Th); Th4=mm(Th2,Th2)
print("theta^4=I:",Th4==I, " theta^2=I:",Th2==I)
plus=[j for j in range(1,39) if app(Th2,E[Y(j)])==E[Y(j)]]
minus=[j for j in range(1,39) if app(Th2,E[Y(j)])==[-x for x in E[Y(j)]]]
print("sigma=+1 on y:",plus); print("sigma=-1 on y:",minus, len(minus))
print("theta(y5):",{k-2:str(c) for k,c in enumerate(app(Th,E[Y(5)])) if c})
dens=set(); 
for r in Th:
    for x in r: dens.add(x.denominator)
print("theta denominators (integral basis):",dens)
dens=set()
for a in range(n):
    for b in range(n):
        for c in T[a][b].values(): dens.add(c.denominator)
print("structure const denominators:",dens)
# centre
import sympy
Mad=sympy.Matrix([[sympy.Rational(x.numerator,x.denominator) for x in sum([[br(E[a],E[b])[k] for k in range(n)] for b in range(n)],[])] for a in range(n)])
print("rank of a -> ad a:",Mad.rank())
cent=[a for a in range(n) if all(not any(br(E[a],E[b])) for b in range(n))]
print("central basis vectors:",[a-2 for a in cent])
# [M,M]
span=sympy.Matrix([[sympy.Rational(x.numerator,x.denominator) for x in br(E[a],E[b])] for a in range(n) for b in range(a+1,n)])
print("dim [M,M]:",span.rank())
import pickle; pickle.dump({'T':[[{k:(c.numerator,c.denominator) for k,c in T[i][j].items()} for j in range(n)] for i in range(n)],'Th':[[(x.numerator,x.denominator) for x in r] for r in Th]},open('Loc2_ver2_alg.pkl','wb'))

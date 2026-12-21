"""Use exact integer phase identities on the forced period-two words."""
from itertools import combinations
from collections import defaultdict
from math import lcm,gcd
import sympy as sp
from sympy.matrices.normalforms import smith_normal_decomp
from period2_gpt62astra_r2 import census

def equations(words):
    rows=[]; rhs=[]; tags=[]
    idx={w:i for i,w in enumerate(words)}
    for j in (1,2,3):
        i=0
        k,l=sorted(set(range(4))-{i,j})
        cols=defaultdict(list)
        for w in words: cols[w[i],w[j]].append(w)
        for v1,v2 in combinations(cols.values(),2):
            v1=sorted(v1,key=lambda w:(w[k],w[l]))
            v2=sorted(v2,key=lambda w:(w[k],w[l]))
            if [(w[k],w[l]) for w in v1]!=[(w[k],w[l]) for w in v2]:continue
            x,y=v1
            z,t=v2
            row=[0]*len(words)
            for w,s in [(x,1),(y,-1),(z,-1),(t,1)]:row[idx[w]]=s
            rows.append(row);rhs.append(2);tags.append(f"R {i}{j} {x} {t}")
    for w in words:
        z=w[1],w[0],w[3],w[2]
        if w>z:continue
        row=[0]*len(words);row[idx[z]]=1;row[idx[w]]=-1
        # T psi=-i psi: amp(pi w) = i sign(pi w) amp(w).
        rows.append(row);rhs.append((1+2*((z[0]>>1)+(z[2]>>1)))%4);tags.append(f"T {w}")
    return sp.Matrix(rows),sp.Matrix(rhs),tags

def run():
    for ws,n in census():
        A,b,tags=equations(ws)
        certs=[]
        for z in A.T.nullspace():
            zv=list(z)
            den=lcm(*(int(v.q) for v in zv))
            c=[int(v*den) for v in zv]
            div=gcd(*c); c=sp.Matrix([v//div for v in c])
            assert c.T*A == sp.zeros(1,A.cols)
            v=int((c.T*b)[0])%4
            if v:certs.append((c,v))
        D,S,T=smith_normal_decomp(A,domain=sp.ZZ)
        assert S*A*T==D and abs(S.det())==1 and abs(T.det())==1
        for i in range(A.rank(),A.rows):
            c=S[i,:].T
            assert c.T*A == sp.zeros(1,A.cols)
            v=int((c.T*b)[0])%4
            if v:certs.append((c,v))
        print("Size",len(ws),"matrix",A.shape,"rank",A.rank(),"detected contradictions",len(certs))
        if certs:
            c,v=min(certs,key=lambda cv:sum(x!=0 for x in cv[0]))
            print("Identity",[(str(c[i]),tags[i]) for i in range(A.rows) if c[i]],"rhs/quarter",v)
        else:
            sb=S*b
            y=sp.zeros(A.cols,1)
            for i in range(A.rank()): y[i]=sb[i]/D[i,i]
            phase=T*y
            assert all(t%4==0 for t in A*phase-b)
            print("Feasible fixed-word phases in quarter turns:",list(phase.applyfunc(lambda x:x%4)))

if __name__=="__main__":
    run()

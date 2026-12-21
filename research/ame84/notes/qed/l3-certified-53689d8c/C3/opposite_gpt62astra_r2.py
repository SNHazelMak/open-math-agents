"""Exhaust the 32 obligatory words with each opposite pair differing only in low bit."""
from collections import Counter, defaultdict
from itertools import product,combinations
from phase2_gpt62astra_r2 import equations
from templates_gpt62astra_r2 import models,rot
from rectangle_core_gpt62astra_r2 import prop
from period2_gpt62astra_r2 import census
import sympy as sp
from sympy.matrices.normalforms import smith_normal_decomp

def main():
    for ws,m in census():
        if len(ws)==32:break
    order,req=prop(set(ws))
    fibers=models(order,req)
    orbits=[]
    for h,domains in sorted(fibers.items()):
        if rot(rot(h))!=h or (h&51).bit_count()%2 or rot(h)<h:continue
        packs=[]
        for ls in domains:
            pack=[]
            for f,t in [(h,ls)]+([(rot(h),tuple(map(rot,ls)))] if h!=rot(h) else []):
                for l in t:
                    c=tuple(2*((f>>i)&1)+((l>>i)&1) for i in [0,1,4,5])
                    pack.append(c)
            packs.append(pack)
        orbits.append(packs)
    print("Opposite domains",list(map(len,orbits)),flush=True)
    pairs=list(combinations(range(4),2)); counts=Counter()
    sols=[]
    def rec(k,w,count):
        counts[k]+=1
        if k==len(orbits):
            assert len(w)==32
            for j in (1,2,3):
                a=[0,j];b=[v for v in range(4) if v not in a];rs=defaultdict(set)
                for s in w:rs[tuple(s[i] for i in a)].add(tuple(s[i] for i in b))
                if len({tuple(sorted(v)) for v in rs.values()})!=8:return
            sols.append(w)
            return
        for pack in orbits[k]:
            delta=Counter((i,t,x[i],x[t]) for x in pack for i,t in pairs)
            if any(count[s]+d>2 for s,d in delta.items()):continue
            rec(k+1,w+pack,count+delta)
    rec(0,[],Counter())
    print("Search nodes by depth",sorted(counts.items()),"all three coarse splits K2,2",len(sols),flush=True)
    if sols:print("Example"," ".join("".join(map(str,w)) for w in sorted(sols[0])))
    valid=[]
    for words in sols:
        rows=[]; rhs=[]
        for j in (1,2,3):
            rc=defaultdict(list)
            for w in words:rc[w[0],w[j]].append(w)
            col=lambda w:tuple(w[i] for i in range(1,4) if i!=j)
            for a,b in combinations(rc.values(),2):
                if set(map(col,a))!=set(map(col,b)):continue
                v=[0]*32
                for W,sg in [(a,1),(b,-1)]:
                    u,t=sorted(W,key=col)
                    v[words.index(u)]=sg;v[words.index(t)]=-sg
                rows.append(v);rhs.append(2)
        for w in words:
            a,b,c,d=w;z=(b^1,a,d^1,c)
            v=[0]*32;v[words.index(w)]=-1;v[words.index(z)]=1
            rows.append(v);rhs.append((1+2*((b>>1)+(d>>1)))%4)
        A=sp.Matrix(rows);B=sp.Matrix(rhs)
        sn,s,t=smith_normal_decomp(A,domain=sp.ZZ)
        sb=s*B
        assert s*A*t==sn
        if any(sb[i]%4 for i in range(32,len(sb)) if not any(sn.row(i))) or any(
                sb[i]%4 for i in range(32) if not any(sn.row(i))):
            continue
        v=sp.zeros(32,1)
        for i in range(32):
            if sn[i,i]: v[i]=sb[i]/sn[i,i]
        assert all(z%4==0 for z in A*t*v-B)
        valid.append(words)
    print("Phase-compatible opposite types",len(valid),flush=True)
    return ws,valid

if __name__=="__main__":main()

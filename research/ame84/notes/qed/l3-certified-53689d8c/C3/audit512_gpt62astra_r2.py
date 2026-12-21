"""Independent verifier for the finite minimum-support exclusion (stdlib only).

Use --emit-rup once with python-sat installed to generate the saved proof.
The default verifier neither imports a solver nor runs modular elimination.
"""
import json
import sys
from pathlib import Path
from itertools import product, permutations, combinations
from collections import defaultdict, Counter

ROOT=Path(__file__).resolve().parent
SMALL="0002 0020 0200 0222 1113 1131 1311 1333 2000 2022 2202 2220 3111 3133 3313 3331"
LARGE="0002 0020 0103 0121 0210 0232 0311 0333 1012 1030 1113 1131 1200 1222 1301 1323 2001 2023 2100 2122 2213 2231 2312 2330 3011 3033 3110 3132 3203 3221 3302 3320"
def decode(s):return tuple(map(int,s))
def sw(w):return w[1],w[0],w[3],w[2]
def parity(w):return sum(u//2 for u in w)%2

def fixed_cnf():
    words=[t for t in product(range(4),repeat=4) if parity(t)]
    reps=sorted(set(min(t,sw(t)) for t in words))
    var={t:1+reps.index(min(t,sw(t))) for t in words}
    cnf=set()
    def forbid(cl):
        vs=set(cl)
        if not any(-z in vs for z in vs):
            cnf.add(tuple(sorted(vs)))
    for u,v in combinations(words,2):
        if sum(a!=b for a,b in zip(u,v))==1:forbid([-var[u],-var[v]])
    for ij in combinations(range(4),2):
        i,j=ij; other=sorted(set(range(4))-set(ij))
        def left(w):return w[i],w[j]
        def right(w):return tuple(w[k] for k in other)
        edges={(left(w),right(w)):var[w] for w in words}
        for r in product(range(4),repeat=2):
            labels=[var[w] for w in words if left(w)==r]
            for triple in combinations(labels,3):forbid([-t for t in triple])
            for a,x in enumerate(labels):forbid([-x]+[z for b,z in enumerate(labels) if a!=b])
            if ij in [(0,1),(2,3)] and r[0]==r[1]:forbid(labels)
        for r,t in edges:
            for a,b in edges:
                if r==a or t==b or (a,t) not in edges:continue
                clause=[-edges[r,t],-edges[a,b],-edges[a,t]]
                if (r,b) in edges:clause.append(edges[r,b])
                forbid(clause)
    for i in range(4):
        groups=defaultdict(list)
        for w in words:groups[tuple(u//2 for u in w),w[i]%2].append(var[w])
        for vals in groups.values():
            for vs in combinations(vals,3):forbid([-z for z in vs])
    perms=[p for p in permutations(range(4)) if (p[0]//2)==(p[1]//2)]
    for record,wanted in [(SMALL,8),(LARGE,16)]:
        family=set()
        for x,y,sa,sb,ab in product(perms,perms,range(2),range(2),range(2)):
            image=[]
            for t in record.split():
                a,b,c,d=decode(t)
                u=(x[a],x[b])[::(-1 if sa else 1)]
                v=(y[c],y[d])[::(-1 if sb else 1)]
                image.append(u+v if not ab else v+u)
            family.add(frozenset(image))
        assert len(family)==wanted
        for choice in family:
            assert all(sw(w) in choice for w in choice)
            forbid([-var[w] if w in choice else var[w] for w in reps])
    return sorted(cnf)

def rup(cnf):
    fp=ROOT/'fixed512_gpt62astra_r2.drup'
    if '--emit-rup' in sys.argv:
        from pysat.solvers import Glucose4
        with Glucose4(bootstrap_with=cnf, with_proof=True) as s:
            assert not s.solve()
            fp.write_text('\n'.join(s.get_proof())+'\n',encoding='ascii')
    cls=[]; occ=defaultdict(list)
    def add(cl):
        p=sum(1<<(t-1) for t in cl if t>0)
        n=sum(1<<(-t-1) for t in cl if t<0)
        m=len(cls);cls.append((p,n))
        for t in cl:occ[t].append(m)
    for c in cnf:add(c)
    count=0; last=None
    for st in fp.read_text(encoding='ascii').splitlines():
        if st.startswith('d'):continue
        row=list(map(int,st.split()));assert row[-1]==0
        last=row[:-1]; vals=[-t for t in last]
        vals.extend((x if p else -x) for p,n in cls if (p|n).bit_count()==1
                    for x in [(p|n).bit_length()])
        p=n=0; conflict=False
        while vals and not conflict:
            t=vals.pop();v=1<<(abs(t)-1)
            if v&(n if t>0 else p):conflict=True;break
            if v&(p if t>0 else n):continue
            if t>0:p|=v
            else:n|=v
            for k in occ[-t]:
                a,b=cls[k]
                if a&p or b&n:continue
                rem=(a|b)&~(n|p)
                if not rem:conflict=True;break
                if rem&(rem-1)==0:
                    vals.append(rem.bit_length()*(1 if rem&a else -1))
        assert conflict, ("not RUP",st)
        add(last);count+=1
    assert last==[]
    print("Fixed-word exhaustion: verified RUP contradiction on",len(cnf),"initial clauses;",count,"derived.")

def small():
    m=Counter()
    for ij,x,t,sg in [((0,1),"0200","2022",-1),((0,2),"0002","2220",-1),
                         ((0,3),"0002","2220",1)]:
        y=''.join(x[i] if i in ij else t[i] for i in range(4))
        z=''.join(t[i] if i in ij else x[i] for i in range(4))
        assert {x,y,z,t}<=set(SMALL.split())
        for k,v in [(x,sg),(t,sg),(y,-sg),(z,-sg)]:m[k]+=v
    assert not any(m.values()) and (-2-2+2)%4==2
    print("16-word phase identity: zero coefficient vector, RHS 2 mod 4.")

def opposite_cases():
    def step(w):a,b,c,d=w;return b^1,a,d^1,c
    opts=[]
    allw=set(product(range(4),repeat=4))
    for hi in product((0,1),repeat=4):
        if sum(hi)%2 or hi>sw(hi):continue
        ws=[w for w in allw if tuple(x//2 for x in w)==hi]
        vals=set()
        for v in combinations(ws,4):
            if any(sum(w[i]%2 for w in v)!=2 for i in range(4)):continue
            if any(sum(a!=b for a,b in zip(u,t))==1 for u,t in combinations(v,2)):continue
            c=frozenset(v)
            orbit=c|frozenset(map(step,c))
            if len(orbit)!=(4 if hi==sw(hi) else 8) or set(map(step,orbit))!=orbit:continue
            vals.add(orbit)
        opts.append(vals)
    cases=set()
    for packs in product(*opts):
        ws=frozenset().union(*packs)
        for j in (1,2,3):
            rem=sorted({1,2,3}-{j})
            rows=defaultdict(set)
            for w in ws:rows[w[0],w[j]].add(tuple(w[i] for i in rem))
            ps=Counter(map(frozenset,rows.values()))
            if len(ps)!=8 or any(n!=2 or len(x)!=2 for x,n in ps.items()):break
            if set().union(*ps)!=set(product(range(4),repeat=2)):break
        else:cases.add(ws)
    print("Independent opposite domains",list(map(len,opts)),"survivors",len(cases))
    return cases

def check_duals():
    D=set(map(decode,LARGE.split()))
    pairs=((0,2),(1,3),(4,6),(5,7))
    def embed(w,flip):a,b,c,d=w;return (a,b,a^flip,b^flip,c,d,c^flip,d^flip)
    def rotate(w):return (w[3],*w[:3],w[7],*w[4:7])
    def highword(w):return tuple(x//2 for x in w)
    F0={embed(w,0) for w in D}
    initial=set(F0)
    for w in product(range(4),repeat=8):
        h=highword(w)
        if sum(h)%2:continue
        delta=sum(h[i]!=h[j] for i,j in pairs)
        if sum(w[i]==w[j] for i,j in pairs)!=(delta==2):continue
        if not delta and sum(h[i] for i,j in pairs)%2:continue
        if any(sum(a!=b for a,b in zip(w,v))<3 for v in F0):continue
        for sel in product(range(2),repeat=4):
            u=tuple(w[t[s]] for t,s in zip(pairs,sel))
            v=tuple(w[t[s^1]] for t,s in zip(pairs,sel))
            if (u in D)!=(v in D):break
        else:initial.add(w)
    assert len(initial)==6304
    entries=json.loads((ROOT/'cert512_gpt62astra_r2.json').read_text(encoding='ascii'))
    cases=opposite_cases()
    assert len(entries)==len(cases)==16
    assert {frozenset(map(decode,e['opposite'])) for e in entries}==cases
    cuts=list(combinations(range(8),4))
    def cat(w,c):
        x=0
        for i in c:x=4*x+w[i]
        return x
    cutmap={sum(1<<i for i in c):c for c in cuts}
    def proj(w,m):
        if m<256:return cat(w,cutmap[m])
        return 2*sum((x//2)<<i for i,x in enumerate(w))+(w[m-256]%2)
    for ix,e in enumerate(entries):
        F=F0|{embed(decode(w),1) for w in e['opposite']}
        hi={highword(w) for w in F}
        assert len(hi)==16 and len(F)==64
        cand=F|{w for w in initial if highword(w) not in hi and
                all(sum(a!=b for a,b in zip(w,v))>=3 for v in F)}
        # Directly enumerate candidate four-corner blocks for each relevant
        # edge, requiring these blocks to contain every seed in its row/col.
        # Simultaneous passes, rather than the generator's ordered pruning.
        for _ in range(8):
            remove=set()
            for c in cuts[:35]:
                j=sorted(set(range(8))-set(c))
                M={(cat(w,c),cat(w,j)):w for w in cand}
                R=defaultdict(set);C=defaultdict(set);fr=defaultdict(set);fc=defaultdict(set)
                for (a,b),w in M.items():
                    R[a].add(b);C[b].add(a)
                    if w in F:fr[a].add(b);fc[b].add(a)
                for (a,b),w in M.items():
                    if w in F:continue
                    if len(fr[a])>=2 or len(fc[b])>=2:
                        remove.add(w);continue
                    for d in fr[a] or R[a]-{b}:
                        if d==b:continue
                        if (fc[b] or (C[b]-{a})).intersection(C[d]):break
                    else:remove.add(w)
            if not remove:break
            cand-=remove
        terms=defaultdict(Counter)
        for m,v,s in e['dual']:
            assert m in cutmap or 256<=m<264
            assert (0<=v<256 if m<256 else 0<=v<512 and not (v//2).bit_count()%2)
            assert s in (1,2)
            terms[m][v]+=s
        def coef(w):return sum(vals.get(proj(w,m),0) for m,vals in terms.items())%3
        rhs=2*sum(sum(vs.values()) for vs in terms.values())-sum(map(coef,F))
        assert rhs%3==1
        orbits=set(cand-F); n=0
        while orbits:
            w=next(iter(orbits));u=rotate(w);o={w}
            while u!=w:o.add(u);u=rotate(u)
            assert o<=orbits and sum(map(coef,o))%3==0
            orbits-=o;n+=1
        print("Case",ix,"verified",len(e['dual']),"rows on",n,"free orbits: 0 = 1 mod 3.")

if __name__=="__main__":
    rup(fixed_cnf());small();check_duals()

# Reviewer check: the diagonal-relaxation symmetry group of proof_gpt62astra_r2 Sec. 7 is transitive on each of its 13 classes.
from itertools import product, permutations
pairs=((0,2),(1,3),(4,6),(5,7))
words=[w for w in product(range(4),repeat=8) if sum(x//2 for x in w)%2==0]
idx={w:i for i,w in enumerate(words)}
par=list(range(len(words)))
def find(x):
    while par[x]!=x: par[x]=par[par[x]]; x=par[x]
    return x
def union(a,b):
    a,b=find(a),find(b)
    if a!=b: par[a]=b
gens=[]
def permpairs(perm):
    def g(w):
        out=[None]*8
        for src,dst in zip(pairs,[pairs[p] for p in perm]):
            out[dst[0]]=w[src[0]]; out[dst[1]]=w[src[1]]
        return tuple(out)
    return g
gens.append(permpairs((1,0,2,3))); gens.append(permpairs((1,2,3,0)))
def swapin(k):
    def g(w):
        w=list(w); i,j=pairs[k]; w[i],w[j]=w[j],w[i]; return tuple(w)
    return g
gens+= [swapin(k) for k in range(4)]
def hiflip(k1,k2):
    def g(w):
        w=list(w)
        for k in (k1,k2):
            for i in pairs[k]: w[i]^=2
        return tuple(w)
    return g
gens+=[hiflip(0,1),hiflip(1,2),hiflip(2,3)]
def lowflip(k,hv):
    def g(w):
        w=list(w)
        for i in pairs[k]:
            if w[i]//2==hv: w[i]^=1
        return tuple(w)
    return g
gens+=[lowflip(k,hv) for k in range(4) for hv in (0,1)]
for w in words:
    for g in gens:
        union(idx[w],idx[g(w)])
def cls(w):
    h=[x//2 for x in w]
    b=sum(h[i]!=h[j] for i,j in pairs); e=sum(w[i]==w[j] for i,j in pairs)
    c=sum(h[i] for i,j in pairs)%2 if b==0 else -1
    return (b,e,c)
from collections import defaultdict
orb=defaultdict(set); size=defaultdict(int)
for w in words:
    orb[cls(w)].add(find(idx[w])); size[cls(w)]+=1
print("classes",len(orb))
for k in sorted(orb): print(k,size[k],"orbits",len(orb[k]))
print("all transitive:",all(len(v)==1 for v in orb.values()))

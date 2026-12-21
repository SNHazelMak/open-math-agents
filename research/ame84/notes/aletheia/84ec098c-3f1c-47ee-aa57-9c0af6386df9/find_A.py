import numpy as np, itertools, pickle
import gamma as gm
gens=gm.load_gens()
rng=np.random.default_rng(0)
def eq(g,h): return np.array_equal(g[0],h[0]) and np.array_equal(g[1],h[1]) and g[2]==h[2]
def is_id(g): return eq(g,gm.IDENT)
cands=[]
for trial in range(4000):
    L=rng.integers(1,9)
    g=gm.IDENT
    for _ in range(L): g=gm.compose(gens[rng.integers(len(gens))],g)
    if g[2] or is_id(g): continue
    # take power to get an involution
    h=g
    for k in range(1,25):
        h2=gm.compose(h,h)
        if is_id(h2): break
        h=gm.compose(g,h) if False else h2
    if is_id(gm.compose(h,h)) and not is_id(h): cands.append(h)
uniq=[]
for c in cands:
    if not any(eq(c,u) for u in uniq): uniq.append(c)
print('distinct involutions found',len(uniq))
best=[]
for start in range(min(60,len(uniq))):
    S=[uniq[start]]
    order=rng.permutation(len(uniq))
    for i in order:
        c=uniq[i]
        if all(eq(gm.compose(c,s),gm.compose(s,c)) for s in S):
            # independent? check not in generated group
            S.append(c)
    # rank of generated group
    grp=[gm.IDENT]
    for s in S:
        new=[gm.compose(s,g) for g in grp]
        if any(eq(new[0],g) for g in grp): continue
        grp=grp+new
    if len(grp)>len(best): best=grp; gensA=S
print('largest elementary abelian found: order',len(best))
pts=np.zeros(gm.NK,int)
orbit_sizes=np.bincount(np.unique(np.min(np.stack([g[0] for g in best]),axis=0),return_counts=True)[1])
print('A-orbit size histogram',dict((i,c) for i,c in enumerate(orbit_sizes) if c))
with open('A_group.pkl','wb') as f: pickle.dump(best,f)

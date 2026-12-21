import numpy as np, pickle, gamma as gm, blocks as bl
P,S,nb=bl.load_A(); nA=len(P)
key={ (P[i].tobytes(),S[i].astype(np.int8).tobytes()):i for i in range(nA)}
gens=gm.load_gens()
Agens=[(P[1<<b],S[1<<b].astype(np.int8),False) for b in range(nb)]
rng=np.random.default_rng(1)
found={}
def conj_map(g):
    gi=gm.inverse(g); out=[]
    for a in Agens:
        h=gm.compose(g,gm.compose(a,gi))
        if h[2]: return None
        k=key.get((h[0].tobytes(),h[1].tobytes()))
        if k is None: return None
        out.append(k)
    return tuple(out)
for trial in range(3000):
    g=gm.IDENT
    for _ in range(rng.integers(1,10)): g=gm.compose(gens[rng.integers(len(gens))],g)
    m=conj_map(g)
    if m is not None: found[m]=g
print('distinct normaliser actions on A found',len(found))
# induced action on characters: chi_j(c) -> chi_j(g^-1 c g); character index j' with chi_j'(c)=chi_j(phi^-1(c))
acts=[]
for m in found:
    # phi(e_b)=m[b] (as bitmasks); phi linear over GF(2)
    M=np.array([[ (m[b]>>i)&1 for b in range(nb)] for i in range(nb)])  # column b = image of e_b
    acts.append(M)
# orbits on characters j under j -> j o phi : chi_j(phi(c)) = (-1)^{j . M c} -> j' = M^T j
orb=list(range(nA))
def find(x):
    while orb[x]!=x: x=orb[x]
    return x
for M in acts:
    for j in range(nA):
        jv=np.array([(j>>i)&1 for i in range(nb)]); jp=(M.T@jv)%2
        j2=int(sum(int(b)<<i for i,b in enumerate(jp)))
        a,b=find(j),find(j2)
        if a!=b: orb[max(a,b)]=min(a,b)
classes={}
for j in range(nA): classes.setdefault(find(j),[]).append(j)
B=pickle.load(open('blocks.pkl','rb'))
print('character classes',len(classes))
tot=0
for r,js in classes.items():
    tot+=len(B['blocksV'][r])**2
print('sum of squares of representative V blocks',tot)
pickle.dump({'classes':classes},open('char_classes.pkl','wb'))

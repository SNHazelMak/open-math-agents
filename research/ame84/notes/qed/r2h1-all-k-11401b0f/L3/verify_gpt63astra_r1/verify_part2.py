"""Independent checks for L3/proof_gpt63astra_r1.md, part 2 (sections 5-7, graph obstruction sanity)."""
import itertools, random
from fractions import Fraction
import numpy as np
random.seed(7); rng=np.random.default_rng(7)
def out(*a): print(' '.join(str(x) for x in a),flush=True)
X=np.arange(65536)
bits=[(X>>k)&1 for k in range(16)]          # bit k; site i owns bits 2i,2i+1
cuts=[A for A in itertools.combinations(range(8),4) if 0 in A]
def mat(fv,A):
    B=[i for i in range(8) if i not in A]
    let=lambda i:(X>>(2*i))&3
    r=sum(let(A[t])<<(2*t) for t in range(4)); c=sum(let(B[t])<<(2*t) for t in range(4))
    M=np.zeros((256,256),dtype=fv.dtype); M[r,c]=fv; return M,B
def D_signs(sgn):
    res=[]
    for A in cuts:
        M,B=mat(sgn.astype(np.int64),A); G=M@M.T
        res.append(Fraction(int((G*G).sum()-256**3),256**3))
    return res
def rank2(rows):
    rows=list(rows); r=0
    for bp in range(64):
        piv=next((k for k in range(r,len(rows)) if rows[k]>>bp&1),None)
        if piv is None: continue
        rows[r],rows[piv]=rows[piv],rows[r]
        for k in range(len(rows)):
            if k!=r and rows[k]>>bp&1: rows[k]^=rows[r]
        r+=1
    return r
def kerBA(G,A):
    B=[i for i in range(8) if i not in A]
    Ab=[2*i+e for i in A for e in (0,1)]; Bb=[2*j+e for j in B for e in (0,1)]
    return 2**(8-rank2([sum(int(G[b,a])<<t for t,a in enumerate(Ab)) for b in Bb]))
def quad_sign(G):
    F=np.zeros(65536,dtype=np.int64)
    for p in range(16):
        for q in range(p+1,16):
            if G[p,q]: F^=bits[p]&bits[q]
    return F
def rand_graph():
    G=np.triu(rng.integers(0,2,(16,16)),1); return (G+G.T)%2

# ---- 6. affine subspace reflections: exact mean identity ----
for trial in range(2):
    while True:
        L=rng.integers(0,2,(7,16))
        if rank2([int(''.join(map(str,row)),2) for row in L])==7: break
    Ls=[L[:3],L[3:]]; avals=[rng.integers(0,2,3),rng.integers(0,2,4)]
    G0=rand_graph(); F=quad_sign(G0)
    for Lj,aj in zip(Ls,avals):
        ind=np.ones(65536,dtype=np.int64)
        for row,a in zip(Lj,aj):
            val=np.zeros(65536,dtype=np.int64)
            for k in range(16):
                if row[k]: val^=bits[k]
            ind&=(val==a).astype(np.int64)
        F^=ind
    D=D_signs(1-2*F)
    def alts(h):
        ps=list(itertools.combinations(range(h),2)); res=[]
        for e in itertools.product((0,1),repeat=len(ps)):
            R=np.zeros((h,h),dtype=int)
            for (p,q),x in zip(ps,e):
                R[p,q]=R[q,p]=x
            res.append(R)
        return res
    dists=[]
    for Lj in Ls:
        h=len(Lj); al=alts(h); pz=Fraction(1)-Fraction(8,2**h)
        d=[(Fraction(8,2**h)/len(al),R) for R in al]; d.append((pz,np.zeros((h,h),dtype=int)))
        dists.append(d)
    E=[Fraction(0)]*35
    for (w1,R1),(w2,R2) in itertools.product(*dists):
        if w1*w2==0: continue
        G=(G0+Ls[0].T@R1@Ls[0]+Ls[1].T@R2@Ls[1])%2
        for c,A in enumerate(cuts): E[c]+=w1*w2*kerBA(G,A)
    out(f'[6] affine reflections (h=3,4) trial {trial}: 1+D_A == E|ker| on all cuts: {all(1+D[c]==E[c] for c in range(35))}; sum D_A={float(sum(D)):.4f}')

# ---- 7. cubic signs: S_u in {0,|R_u cap F2^B|} and 1+D_A=(1/256) sum_u S_u ----
F=np.zeros(65536,dtype=np.int64)
for _ in range(40):
    p,q,r=sorted(random.sample(range(16),3)); F^=bits[p]&bits[q]&bits[r]
for _ in range(40):
    p,q=random.sample(range(16),2); F^=bits[p]&bits[q]
Fl=[int(t) for t in F]
def d2(u,v,x): return Fl[x]^Fl[x^u]^Fl[x^v]^Fl[x^u^v]
D=D_signs(1-2*F); allok=True
for c,A in enumerate(cuts[:4]):
    B=[i for i in range(8) if i not in A]
    Am=sum(3<<(2*i) for i in A); Bm=sum(3<<(2*i) for i in B)
    us=[u for u in range(65536) if u&~Am==0]; vs=[v for v in range(65536) if v&~Bm==0]
    tot=0
    for u in us:
        S=0; cnt=0
        for v in vs:
            c0=d2(u,v,0)
            if all(d2(u,v,1<<k)==c0 for k in range(16)):
                cnt+=1; S+=1-2*c0
        if S not in (0,cnt): allok=False
        tot+=S
    if Fraction(tot,256)!=1+D[c]: allok=False
out(f'[7] cubic sign: S_u in {{0,|R_u^B|}} and 1+D_A=(1/256)sum S_u on 4 cuts: {allok}')

# ---- 8. section 7 low-bit self-orthogonality on orthogonal dyadic 256x256 matrices ----
def selforth(z):
    P=z%2; Dif=(P[1:]^P[0])  # spans all row differences
    return int(((Dif@Dif.T)%2).sum())==0
j=np.arange(256); a1,a2=j//16,j%16
for m,name in [(4,'DFT16xDFT16'),(5,'DFT16xDFT16 scaled by 2, mod 32')]:
    base=(np.outer(a1,a1)+np.outer(a2,a2))%16*(2**(m-4))
    for t in range(3):
        z=(base+rng.integers(0,2**m,256)[:,None]+rng.integers(0,2**m,256)[None,:])
        z=z[rng.permutation(256)][:,rng.permutation(256)]%2**m
        zeta=np.exp(2j*np.pi*z/2**m); G=zeta@zeta.conj().T
        orth=np.allclose(G,256*np.eye(256))
        # divide by largest common power of two after gauge z-z[0,0]
        zz=(z-z[0,0])%2**m; e=0
        while e<m-1 and np.all(zz%2**(e+1)==0): e+=1
        zz=zz//2**e
        out(f'[8] {name} trial {t}: orthogonal={orth}, row-diff span self-orthogonal={selforth(zz)}, col={selforth(zz.T)}')
zr=rng.integers(0,16,(256,256)); out(f'[8] control random labels: self-orthogonal={selforth(zr)} (expected False)')

# ---- 9. graph obstruction sanity: local search for 16x16 graph with all 35 blocks invertible (numerical evidence only) ----
best=99
for restart in range(3):
    G=rand_graph(); cur=sum(kerBA(G,A)>1 for A in cuts)
    for step in range(3000):
        p,q=random.sample(range(16),2)
        if p//2==q//2: continue
        G[p,q]^=1; G[q,p]^=1
        new=sum(kerBA(G,A)>1 for A in cuts)
        if new<=cur or random.random()<0.02: cur=new
        else: G[p,q]^=1; G[q,p]^=1
        best=min(best,cur)
out(f'[9] local search: minimum number of singular crossing blocks found = {best} (BMS predicts >=1)')

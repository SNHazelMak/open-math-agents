"""Independent checks for L3/proof_gpt63astra_r1.md (verifier, round 1).
All checks are exact (integer / Fraction arithmetic) unless marked."""
import itertools, random
from fractions import Fraction
from math import comb, ceil
import numpy as np
random.seed(20261222)
OUT=[]
def out(*a):
    s=' '.join(str(x) for x in a); print(s,flush=True); OUT.append(s)

# ---- 1. Section 2 inequality: 81+27 sum eps(t_j)+9 sum eps(t_j+t_l) >= 27 ----
for M in (16,32):
    H=M//2
    eps=lambda t:(1 if t%M==0 else (-1 if t%M==H else 0))
    mn=min(81+27*sum(eps(t) for t in ts)+9*sum(eps(ts[i]+ts[j]) for i,j in itertools.combinations(range(4),2))
           for ts in itertools.product(range(M),repeat=4))
    out(f'[1] M={M}: min known part = {mn}  (claim >=27, need >13)')
for p in range(5):
    for r in range(5-p):
        q=4-p-r
        lhs=9+3*(p-r)+comb(r,2)+comb(p,2)-r*p-comb(q,2)
        assert lhs==3+2*p*(3-r), (p,r)
out('[1] closed form 3+2p(3-r) verified for all (p,r,q)')
assert 4*3+1==13 and 81+4*27+6*9+13==256

# ---- 2. robust counts ----
pairs=[2**(d0-1)*3**(4-d0) for d0 in range(1,5)]
num=3**8+8*3**7+28*3**6
out('[2] disjoint pairs per d0:',pairs,'min',min(pairs),'; P(<=2 exc)=',Fraction(num,4**8),'; ceil(56/P)=',ceil(Fraction(56*4**8,num)))

# ---- 3. rounding lemma, exhaustive on normalized tables mod 8 and mod 16 ----
P={0:(0,0),1:(1,0),2:(0,1)}
Gs=[np.array(g).reshape(2,2) for g in itertools.product((0,1),repeat=4)]
def bit(G,a,a2,b,b2):
    x=np.array(P[a])^np.array(P[a2]); y=np.array(P[b])^np.array(P[b2]); return int(x@G@y)%2
pp=[(0,1),(1,2),(0,2)]
for M in (8,16):
    H=M//2; bad=0
    for v in itertools.product(range(M),repeat=4):
        V=[[0,0,0],[0,v[0],v[1]],[0,v[2],v[3]]]
        cons=[]
        for (a,a2) in pp:
            for (b,b2) in pp:
                R=(V[a][b]-V[a2][b]-V[a][b2]+V[a2][b2])%M
                if R in (0,H): cons.append((a,a2,b,b2,0 if R==0 else 1))
        if not any(all(bit(G,*c[:4])==c[4] for c in cons) for G in Gs): bad+=1
    out(f'[3] rounding lemma mod {M}: tables without a faithful G = {bad} (claim 0)')

# helpers on F_2^16 (site i owns bits 2i,2i+1; letter = 2-bit value)
def word_bits(x):  # x int 0..65535, site i letter = (x>>(2i))&3
    return x
cuts=[A for A in itertools.combinations(range(8),4) if 0 in A]
assert len(cuts)==35
def mats(fvals):
    """fvals: array over 4^8 words (index = sum letter_i 4^i). yield (A, 256x256 matrix)"""
    idx=np.arange(65536)
    letters=[(idx>>(2*i))&3 for i in range(8)]
    for A in cuts:
        B=[i for i in range(8) if i not in A]
        r=sum(letters[A[t]]<<(2*t) for t in range(4)); c=sum(letters[B[t]]<<(2*t) for t in range(4))
        Mx=np.zeros((256,256),dtype=fvals.dtype); Mx[r,c]=fvals
        yield A,B,Mx
def DA_exact_signs(sgn):
    res=[]
    for A,B,Mx in mats(sgn.astype(np.int64)):
        G=Mx@Mx.T; off=(G*G).sum()-256*256*256
        res.append(Fraction(int(off),256**3))
    return res
def rank2(rows):
    rows=list(rows); r=0
    for bitpos in range(64):
        piv=None
        for k in range(r,len(rows)):
            if rows[k]>>bitpos&1: piv=k;break
        if piv is None: continue
        rows[r],rows[piv]=rows[piv],rows[r]
        for k in range(len(rows)):
            if k!=r and rows[k]>>bitpos&1: rows[k]^=rows[r]
        r+=1
    return r
def ker_BA(Gam,A,B):
    # Gam: 16x16 0/1 numpy; kernel of Gamma_BA acting on A-bits
    Abits=[2*i+e for i in A for e in (0,1)]; Bbits=[2*j+e for j in B for e in (0,1)]
    rows=[sum(int(Gam[b,a])<<t for t,a in enumerate(Abits)) for b in Bbits]
    return 2**(8-rank2(rows))

# ---- 4. Section 4 identity on a small analog (4 sites, 2|2 cuts) with random phases (numerical, float) ----
n=4; N=4**n
f=np.exp(2j*np.pi*np.random.default_rng(1).random(N))
idx=np.arange(N)
worst=0
for A in [(0,1),(0,2),(0,3)]:
    B=[i for i in range(n) if i not in A]
    def sub(x,S): return sum(((x>>(2*i))&3)<<(2*t) for t,i in enumerate(S))
    Mx=np.zeros((16,16),complex); Mx[sub(idx,A),sub(idx,B)]=f
    G=Mx@Mx.conj().T; D=(np.abs(G/16)**2).sum()/16-1
    Amask=sum(3<<(2*i) for i in A); Bmask=sum(3<<(2*i) for i in B)
    us=[u for u in range(N) if u&~Amask==0]; vs=[v for v in range(N) if v&~Bmask==0]
    tot=0
    for u in us:
        for v in vs:
            tot+=np.mean(f*np.conj(f[idx^u])*np.conj(f[idx^v])*f[idx^u^v])
    worst=max(worst,abs(1+D-tot/16))
out(f'[4] analog identity 1+D_A=(1/R)sum_uv E_x(...) : max |error| = {worst:.2e} (numerical)')
# Walsh-product formula check for one (u,v) on F_2^8 with sparse random theta (numerical)
rng=np.random.default_rng(2); nb=8; X=np.arange(2**nb)
masks=rng.choice(np.arange(1,2**nb),12,replace=False); th=rng.random(12)*6
par=lambda a:np.array([bin(int(t)).count('1')&1 for t in np.atleast_1d(a)])
chi=lambda s,x:1-2*par(np.bitwise_and(s,x))
argf=sum(th[k]*chi(masks[k],X) for k in range(12)); ff=np.exp(1j*argf)
err=0
for u,v in [(0b00000011,0b00110000),(0b00000101,0b11000000),(0b1,0b10)]:
    lhs=np.mean(ff*np.conj(ff[X^u])*np.conj(ff[X^v])*ff[X^u^v])
    T=[k for k in range(12) if chi(masks[k],u)[0]==-1 and chi(masks[k],v)[0]==-1]
    rhs=0
    for J in itertools.chain.from_iterable(itertools.combinations(T,r) for r in range(len(T)+1)):
        s=0
        for k in J: s^=int(masks[k])
        if s: continue
        term=1j**len(J)
        for k in T: term*= np.sin(4*th[k]) if k in J else np.cos(4*th[k])
        rhs+=term
    err=max(err,abs(lhs-rhs))
out(f'[4] Walsh expansion of rectangle mean: max |error| = {err:.2e} (numerical)')

# ---- 5. Section 5 exact mean identity for a random global pairwise sign model (exact) ----
beta={(i,j):np.array([[random.randint(0,1) for _ in range(4)] for _ in range(4)]) for i,j in itertools.combinations(range(8),2)}
letters=[(idx2>>(2*i))&3 for i in range(8) for idx2 in [np.arange(65536)]]
F=np.zeros(65536,dtype=np.int64)
for (i,j),b in beta.items(): F^=b[letters[i],letters[j]]
sgn=1-2*F
D=DA_exact_signs(sgn)
# projected graphs for every exceptional choice
pinv={}
def block(i,j,ei,ej):
    oi=[x for x in range(4) if x!=ei]; oj=[x for x in range(4) if x!=ej]
    b=beta[(i,j)]
    # normalized: V(a,b)-V(a,0)-V(0,b)+V(0,0) for ordinary named 0,1,2 = oi
    g=np.zeros((2,2),dtype=int)
    for s in (1,2):
        for t in (1,2):
            g[s-1,t-1]=(b[oi[s],oj[t]]^b[oi[s],oj[0]]^b[oi[0],oj[t]]^b[oi[0],oj[0]])
    return g
blk={}
for (i,j) in beta:
    for ei in range(4):
        for ej in range(4): blk[(i,j,ei,ej)]=block(i,j,ei,ej)
sums=[Fraction(0)]*35
for exc in itertools.product(range(4),repeat=8):
    Gam=np.zeros((16,16),dtype=int)
    for (i,j) in beta:
        g=blk[(i,j,exc[i],exc[j])]; Gam[2*i:2*i+2,2*j:2*j+2]=g; Gam[2*j:2*j+2,2*i:2*i+2]=g.T
    for c,A in enumerate(cuts):
        B=[x for x in range(8) if x not in A]; sums[c]+=ker_BA(Gam,A,B)
ok=all(1+D[c]==sums[c]/65536 for c in range(35))
out(f'[5] pairwise-sign mean identity 1+D_A = E|ker Gamma_BA| on all 35 cuts: {ok}; sum D_A = {sum(D)}')

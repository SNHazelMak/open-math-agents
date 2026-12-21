# Reviewer check of proof_gpt62astra_r2 Sec. 1 (numerical): U0 R^k has a product Choi vector across
# 0127 (A{0,2}+B{0,2}) for even k and 0235 (A{0,2}+B{1,3}) for odd k; spot-check of the block-trace bound.
import sys, numpy as np
sys.path.insert(0, r"..\..\..\aletheia\d92ee5fb-323e-4e01-afa9-c546b27d9322")
from cayley import frame
orbs, dest, phase = frame(4, 2)
n=256
U0=np.zeros((n,n),complex)
for w in range(n): U0[dest[w], w] = 1j**phase[w]
def r(w): return (((w<<2)%n)|(w>>6))^2
R=np.zeros((n,n))
for w in range(n): R[r(w),w]=1
print("U0 R == i R U0:", np.allclose(U0@R,1j*R@U0))
def split(M, keepA, keepB):
    T=M.reshape([4]*8); ax=lambda side,j: (3-j) if side=='A' else 4+(3-j)
    left=[ax('A',j) for j in keepA]+[ax('B',j) for j in keepB]; right=[x for x in range(8) if x not in left]
    return np.transpose(T,left+right).reshape(256,256)
def schmidt(M,kA,kB):
    s=np.linalg.svd(split(M,kA,kB),compute_uv=False); return int((s>1e-9*s[0]).sum())
print("Schmidt ranks (0127-cut, 0235-cut) of U0 R^k, k=0..7:",
      [(schmidt(U0@np.linalg.matrix_power(R,k),[0,2],[0,2]),schmidt(U0@np.linalg.matrix_power(R,k),[0,2],[1,3])) for k in range(8)])
def e(M,kA,kB):
    X=split(M/16,kA,kB)*16; return np.linalg.norm(X@X.conj().T-np.eye(256))/16
w8=np.exp(2j*np.pi/8)
P=[sum(np.linalg.matrix_power(R,k)*np.conj(w8**j)**k for k in range(8))/8 for j in range(8)]
rng=np.random.default_rng(1)
for scale in (0.0,0.05,0.2,1.0):
    V=np.zeros((n,n),complex)
    for j in range(8):
        B=np.linalg.svd(P[j])[0][:,:32]
        A=rng.normal(size=(32,32))+1j*rng.normal(size=(32,32)); Hh=(A+A.conj().T)*scale
        ew,ev=np.linalg.eigh(Hh); V+=B@(ev@np.diag(np.exp(1j*ew))@ev.conj().T)@B.conj().T
    c=[np.trace(Pj@V) for Pj in P]
    lhs=max(e(U0@V,[0,2],[0,2]),e(U0@V,[0,2],[1,3]))
    rhs=max(sum(abs(x)**2 for x in c)/256-1,0)/np.sqrt(255)
    print(f"scale {scale}: max(e0127,e0235)={lhs:.6f} >= bound {rhs:.6f}: {lhs>=rhs-1e-9}")

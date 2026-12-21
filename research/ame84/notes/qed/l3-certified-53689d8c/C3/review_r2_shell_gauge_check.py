# Reviewer check: H = R^4 (Hadamard gauge) satisfies the 15 C1 gauge equations of cayley.gauge(4,2).
import sys, numpy as np
sys.path.insert(0, r"..\..\..\aletheia\d92ee5fb-323e-4e01-afa9-c546b27d9322")
from cayley import gauge
orbs, dest, phase, coords, mat, sel = gauge(4, 2)
n=256
def r(w): return (((w<<2)%n)|(w>>6))^2
R=np.zeros((n,n),dtype=np.int64)
for w in range(n): R[r(w),w]=1
H=np.linalg.matrix_power(R,4)
assert (H==H.T).all() and (H@R==R@H).all()
vals=[]
for a,b,d,im,f in coords:
    x=H[orbs[a,0],orbs[b,d]]
    vals.append(0 if im else int(x))
vals=np.array(vals,dtype=np.int64)
print("gauge rows",mat.shape, "residuals", (mat.astype(np.int64)@vals).tolist())
print("tr H^2 =", int(np.trace(H@H)))

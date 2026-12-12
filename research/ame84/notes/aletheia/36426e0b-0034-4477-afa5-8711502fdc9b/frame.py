"""Reconstruct local Pauli frames from the checkpoint (floating point)."""
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"
from itertools import combinations, permutations
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TEAM = ROOT / "teams" / "55142a4b-9018-4cb8-bfb2-a2ffcfea2bf0"
SOURCE = TEAM / "symmetry" / "verified_s1.npy"
PI = (4, 3, 6, 7, 2, 1, 0, 5)
SHAPE = (4,) * 8
CUTS = [c for c in combinations(range(8), 4) if 0 in c]
def flat(s, c):
    p = tuple(c) + tuple(i for i in range(8) if i not in c)
    return s.reshape(SHAPE).transpose(p).reshape(4**len(c), -1)

def undo(m, c):
    p = tuple(c) + tuple(i for i in range(8) if i not in c)
    return m.reshape(SHAPE).transpose(np.argsort(p)).ravel()

def sym(s):
    x = s.reshape(SHAPE).transpose(np.argsort(PI)).copy()
    x[2:] *= -1
    x[:, 2:] *= -1
    return x.ravel()

def local(s, ops):
    s = s.reshape(SHAPE)
    for i, u in enumerate(ops):
        s = np.moveaxis(np.tensordot(u, s, axes=(1, i)), 0, i)
    return s.ravel()

def operators(s):
    """Extract rank-one involutions and the three balanced signs of each MASA."""
    rng = np.random.default_rng(8149)
    pool = [[np.diag([1., 1., -1., -1.])] for _ in range(8)]
    for k in (3, 4):
        for c in combinations(range(8), k):
            m = flat(s, c)
            a = 4**k * (m @ m.conj().T) - np.eye(4**k)
            if np.linalg.norm(a) < 1e-4:
                continue
            t = a.reshape((4,)*(2*k)).transpose(np.arange(2*k).reshape(2,k).T.ravel()).reshape((16,)*k)
            for j, site in enumerate(c):
                b = np.moveaxis(t, j, 0).reshape(16,-1)
                ev, u = np.linalg.eigh(b@b.conj().T)
                rank = (ev > 1e-8).sum()
                if rank not in (1,3):
                    continue
                h = (u[:, -rank:] @ (rng.normal(size=rank)+1j*rng.normal(size=rank))).reshape(4,4)
                w, v = np.linalg.eigh(h + h.conj().T)
                signs = [[-1,-1,1,1]] if rank == 1 else [[-1,-1,1,1],[-1,1,-1,1],[-1,1,1,-1]]
                for d in signs:
                    o = (v * d) @ v.conj().T
                    ov = max(abs(np.vdot(o, old))/4 for old in pool[site])
                    if ov < .99999:
                        pool[site].append(o)
    return pool

def frame(pool):
    us=[]
    for pool_i in pool:
        # Close under products of projectively commuting operators.
        pp=list(pool_i)
        i=0
        while i<len(pp):
            a=pp[i]
            for b in pp[:i]:
                ab=a@b; val=np.vdot(ab,b@a).real/4
                if abs(val)<.999999: continue
                o=ab if val>0 else 1j*ab
                if abs(np.trace(o))<1e-5 and max(abs(np.vdot(o,t)) for t in pp)<3.99999:
                    pp.append(o)
            i+=1
        def relation(a,b):
            return np.vdot(a@b,b@a).real/4
        def pairs():
            for z1,z2 in combinations(pp,2):
                if relation(z1,z2)<.999999:continue
                for x1 in pp:
                    if relation(z1,x1)>-.999999 or relation(z2,x1)<.999999:continue
                    for x2 in pp:
                        if relation(z1,x2)>.999999 and relation(z2,x2)<-.999999 and relation(x1,x2)>.999999:
                            return z1,z2,x1,x2
        print("local candidates",len(pool_i),len(pp), "frame",pairs() is not None)
        z1,z2,x1,x2=pairs()
        _, v=np.linalg.eigh(z1+2*z2)
        o=v[:,-1]
        u=np.column_stack([o,x2@o,x1@o,x1@x2@o])
        a,_,b=np.linalg.svd(u)
        us.append((a@b).conj().T)
    return us

if __name__ == "__main__":
    s=np.load(SOURCE).ravel()
    us=frame(operators(s))
    t=local(s,us)
    print("amplitude sizes",np.unique(np.round(abs(t),5),return_counts=True))

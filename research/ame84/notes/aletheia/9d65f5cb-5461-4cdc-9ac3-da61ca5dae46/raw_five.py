"""A signed-orbit PSD moment completion for the complete physical five-site convolution
at the separated triangle's five-site output (and all its turns). No SDP solver.
"""
import gzip
import json
import os
import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[var] = "1"
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"a777450f-008e-4a32-9cbb-76330ceb9589"))
import review_checks as rc
import cert_verify as cv
from check_extension import physical_readouts
import numpy as np


def pack(w):
    return sum(int(z) << (4*j) for j,z in enumerate(w))


def word(x):
    return tuple((int(x)>>(4*j))&15 for j in range(8))


def rot(x):
    return ((x & 0x0fff0fff)<<4) | ((x & 0xf000f000)>>12)


def in_h(x):
    p = [(x>>(4*i)^x>>(4*j))&15 for i,j in cv.PAIRS]
    return ((p[0]==0)|(p[0]==4)) & (p[0]==p[1]) & (p[0]==p[2]) & (p[0]==p[3])


def main():
    packfile = json.loads(gzip.decompress((cv.HERE/"extended_primal.json.gz").read_bytes()))
    a,den,key,(hs,hi,cells,ids,*_) = cv.decode_primal(packfile["primal"])
    p = np.array(list(map(int,packfile["p_num"])),np.int64)
    md = 4*int(packfile["p_den"])
    basis = cv.sector()
    means = [physical_readouts(f,p,*basis) for f in ("L","G")]
    def mean(w):
        fam = int(w[0]!=w[2])
        ind = rc.pack(tuple(w[j] for _,j in cv.PAIRS))
        return Q(int(means[fam][ind]),md)
    # g and the identity have a numerator > int64; they never occur in
    # the exact-weight-five matching. Use a negative sentinel and check.
    tab = np.array([a[hi[tuple(u.count(i) for i in range(16))]] if
                    a[hi[tuple(u.count(i) for i in range(16))]]<den else -1
                    for u in product(range(16),repeat=4)],np.int64)
    ct = np.array([[ids[i,j] for j in range(16)] for i in range(16)])
    def nums(x):
        idx = 0
        for i,j in cv.PAIRS:
            idx = 16*idx+ct[(x>>(4*i))&15,(x>>(4*j))&15]
        res = tab[idx]
        assert res.min()>=0 and int(res.max())*33<=den
        return res
    w = rc.word(65538)
    s = pack(w)
    A = [i for i in range(8) if w[i]]
    assert len(A)==5 and mean(w)==-Q(1,27)
    # Excluding 0 and w_i leaves both legs of exact support A. All other
    # non-anchor terms have a low-weight leg, hence identically zero.
    U = np.zeros(1,np.uint32)
    for j in A:
        d=np.array([v for v in range(1,16) if v!=w[j]],np.uint32)
        U=(U[:,None]|(d[None,:]<<(4*j))).ravel()
    V=U^s
    ph=np.zeros(len(U),np.int16)
    for j in A:
        ph += np.array(rc.LOCAL_PHASE)[(U>>(4*j))&15,(V>>(4*j))&15]
    assert len(U)==14**5
    ok=(U<V)&(ph%2==0)
    U,V,ph=U[ok],V[ok],ph[ok]%4
    au,av=nums(U),nums(V)
    inside=in_h(U)
    assert np.array_equal(inside,in_h(V))
    related=np.zeros(len(U),bool)
    t=U
    for _ in range(4):
        related |= (t==V)|((t^0x44444444)==V)
        t=rot(t)
    assert np.array_equal(t,U)
    # The archive has zero means off H in this signed-orbit ansatz only.
    base=Q(0)
    for n in np.flatnonzero((inside|related)&(au!=0)&(av!=0)):
        u,v=word(U[n]),word(V[n])
        val=mean(u)*mean(v) if inside[n] else Q(0)
        if related[n]:
            t,eps=u,1
            signs=set()
            for _ in range(4):
                if t==v: signs.add(eps)
                if tuple(z^4 for z in t)==v:
                    e=rc.pauli_phase(t,(4,)*8)
                    assert not e%2
                    signs.add(eps*(-1)**(e//2))
                t=rc.perm(t,rc.TURN)
                eps*=(-1)**((t[0]^t[4])&1)
            assert len(signs)==1
            val=signs.pop()*Q(int(au[n]),den)
        base+=2*(-1)**(int(ph[n])//2)*val
    fresh=~inside & (au>0)&(av>0)
    for j in A:
        fresh &= ((U>>(4*j))&15!=4) & ((V>>(4*j))&15!=4)
    assert not (fresh&related).any()
    # An odd 5-set has four distinct rotates. The g-translates of these
    # fresh labels all have full support. Thus each eligible raw leg is
    # the ONLY physical representative of its signed orbit on this cut.
    masks={tuple((i//4)*4+(i+k)%4 for i in A) for k in range(4)}
    assert len({frozenset(mask) for mask in masks})==4
    assert len(np.unique(np.r_[U[fresh],V[fresh]]))==2*sum(map(int,fresh))
    q,counts=np.unique(np.minimum(au[fresh],av[fresh]),return_counts=True)
    cap=Q(2*sum(int(v)*int(n) for v,n in zip(q,counts,strict=True)),den)
    rhs=14*mean(w)
    t=(rhs-base)/cap
    assert abs(t)<1 and base+cap*t==rhs
    print("Physical output and sites (cycle positions):",w,A,"mean",mean(w))
    print("Unordered commuting double-full pairs:",len(U),"same signed-label orbit ignoring sign:",
          sum(map(int,related)),"both in H:",sum(map(int,inside)))
    print("Orbit-independent baseline non-anchor coefficient:",base,"required:",rhs)
    print("Fresh unordered disjoint-orbit edges:",sum(map(int,fresh)),"capacity:",cap)
    print("Common signed covariance scale:",t)
    print("All physical summands and the rotated rows pass; normalized raw convolution:",base+cap*t+2*mean(w))
    print("PASS")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()

"""Verify the shell witness barriers by four-site graph kernels and C1 row regeneration."""
from functools import cache
from itertools import product
from pathlib import Path
import sys

import numpy as np

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"twisted-44-nogo-96644ba6"/"L3"))
import transport_verify_r1 as source
sys.path.insert(0,str(HERE.parents[2]/"aletheia"/"d92ee5fb-323e-4e01-afa9-c546b27d9322"))
import pauli_rows as physical


@cache
def kernels(code):
    rows=source.matrix(code)
    ans={}
    from itertools import combinations
    for C in combinations(range(8),4):
        labels=[]
        for choice in product(range(4),repeat=4):
            x=sum(v<<(2*j) for j,v in zip(C,choice))
            if not x:
                continue
            z=0
            for b in range(16):
                if x>>b&1:
                    z^=rows[b]
            if all(j in C or not ((z>>(2*j))&3) for j in range(8)):
                labels.append(tuple(((x>>(2*j))&3)+4*((z>>(2*j))&3) for j in range(8)))
        ans[C]=labels
    return ans


def canonical(p):
    # Packed as most-significant site first; rotate in each half.
    def rot(p):
        return ((p&0xfcfc)>>2)|((p&0x0303)<<6)
    def times_global(p):
        return p^((~(p>>1))&0x5555)
    return np.minimum.reduce([q for v in (p,rot(p),rot(rot(p)),rot(rot(rot(p)))) for q in (v,times_global(v))])


def supersets(code,a,b,sw):
    cert=set()
    # Check that the selected unsigned twists can be signed to give -i.
    mat=source.matrix(code); q=source.graph_phases(mat)
    g=(a&3)|((b&3)<<8); h=(a>>2)|((b>>2)<<8)
    ag=0
    for j in range(16):
        if g>>j&1:
            ag^=mat[j]
    v=next(x for x in range(65536) if x^source.pi(x)==ag^h)
    phi=lambda x: 2*((q[x]+(v&x).bit_count())%2)
    pref=((g&h&3).bit_count()+(g&h&0x300).bit_count())
    sign=(3-pref+phi(g)-phi(0))%4
    assert sign in (0,2)
    for x in range(65536):
        y=source.pi(x)
        assert (pref+sign+2*(h&y).bit_count()+phi(x)-phi(y^g))%4==3
    for k,j in product(range(4),range(2)):
        order=[None]*8
        for src in range(8):
            h,l=divmod(src,4); h^=sw
            if j: l=3-l
            order[4*h+(l+(k if not h else 0))%4]=src
        for C in source.TESTS+("0246",):
            side=[source.LABELS.index(int(i)) for i in C]
            before=tuple(sorted(order[i] for i in side))
            rows=kernels(code)[before]
            if C in ("0127","0235","0246"):
                assert not rows and not kernels(code)[tuple(i for i in range(8) if i not in before)]
            for p in rows:
                w=0
                for i in order:
                    d=(a,b)[i//4]
                    t=p[i]
                    if t and t!=d:
                        s=((t&3)&(d>>2)).bit_count()+((t>>2)&(d&3)).bit_count()
                        v=2+(s%2)
                    else:
                        v=int(t!=0)
                    w=(w<<2)|v
                cert.add(int(canonical(w)))
    return cert


def main():
    a,b,c="000100010100110110010011011001","101001011001110011001000101010","01011022"
    sets=[supersets(*r) for r in [(a,13,3,0),(a,14,15,1),(b,11,6,0),(b,11,6,1),(c,5,6,1)]]
    assert sum(map(len,sets))==len(set.union(*sets))
    print("Verified five disjoint full-C2 failure-type supersets, sizes",list(map(len,sets)))
    omit=supersets(a,5,2,0)
    W=np.unique(np.concatenate([physical.cut_rows(physical.to_cut(C))[0] for C in physical.TESTS]))
    assert len(W)==299140
    w=np.zeros(W.shape,dtype=np.uint32)
    for i in range(8):
        x=W>>(2*i)&3; z=W>>(16+2*i)&3
        lab=(x+4*z)
        t=((lab!=0).astype(np.uint32)+( (lab!=0)&(lab!=8)).astype(np.uint32)
           +((x>>1)&1))
        w=w*4+t
    missed=np.count_nonzero(np.isin(canonical(w),list(omit)))
    assert len(omit)==10 and missed==10128
    print("Regenerated all physical W labels; ten omitted types cover",missed,
          "rows; all remaining",len(W)-missed,"are simultaneously attained at a shell representative.")


if __name__=="__main__":
    main()

"""Test the leading consistency equations when K/I and L/I are 3-spaces.

Pairing is multiplication over F8, projected to F2^2, in the basis
1,z,z^2 with z^3=z+1. Columns index x,y,k and rows w,ell,v.
"""
from itertools import product
from module import span, operator


def masks():
    # Entries correspond to d^2,e^2,[e,d],[d,t],[e,t],t^2.
    for dp,dq,ep,eq in product(range(4),repeat=4):
        d,e=operator((0,dp,dq,0)),operator((0,ep,eq,0))
        if any(d[i]==e[i]==0 for i in (2,4,6)):
            continue
        images={}
        for f,j,h in product(range(8),repeat=3):
            a=(d[f],e[j],d[j]^e[f],d[h]^(f&3),e[h]^(j&3),h&3)
            low=sum((v&1)<<i for i,v in enumerate(a))
            high=sum((v>>1)<<i for i,v in enumerate(a))
            images.setdefault((low,high),[]).append((f,j,h))
        ls=[i for i in range(32) if (i,i+32) in images]
        ws=[i for i in range(32) if (32,i+32) in images]
        ks=[i for i in range(1,32) if (i,i) in images and (0,i) in images]
        for w,l,k in product(ws,ls,ks):
            if (w,l) not in images or len(span((k,l,w)))!=8:
                continue
            yield (dp,dq,ep,eq), (k,w,l), [
                images[t] for t in ((w,l),(32,w+32),(l,l+32),(k,k),(0,k))]


def compatible():
    for op,m,images in masks():
        a=[r[0] for r in images]
        k,w,l=m
        f,j,h=[[(((k>>i)&1)*a[2][s])^(((l>>i)&1)*a[3][s])
                for i in range(5)] for s in range(3)]
        if a[4]!=(h[3],h[4],0):
            continue
        if f[0] or j[1] or f[1]!=j[2] or j[0]!=f[2]:
            continue
        if h[0]!=f[3] or h[1]!=j[4] or h[2]!=f[4]^j[3]:
            continue
        yield op,m,a


if __name__=="__main__":
    from collections import Counter
    print(Counter(len(r[2][0]) for r in masks()))
    print(Counter(r[1] for r in compatible()))

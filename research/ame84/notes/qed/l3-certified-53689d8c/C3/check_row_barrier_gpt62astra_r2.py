"""Verify the hitting certificate by cut kernels and Clifford transvections.

The previously reviewed graph decoder/twist lemma is the only project import.
Independent of the search's frame enumeration, packing/index, incidence
generation, optimization and numerical libraries.
"""
import json
import sys
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"twisted-44-nogo-96644ba6"/"L3"))
import transport_verify_r1 as source


def group():
    I = tuple(range(16))
    gens = [tuple(x ^ (v if ((x & 3) & (v>>2)).bit_count()%2 !=
                                  ((x>>2) & v).bit_count()%2 else 0)
                  for x in I) for v in range(1,16)]
    seen = {I}; stack = [I]
    while stack:
        m = stack.pop()
        for g in gens:
            p = tuple(g[x] for x in m)
            if p not in seen:
                seen.add(p)
                stack.append(p)
    return sorted(seen)


CLIFF = group()
FIX = [g for g in CLIFF if g[8]==8]
assert len(CLIFF)==720 and len(FIX)==48


@cache
def graph_data(code):
    rows = source.matrix(code)
    x,y,z,t,*_ = source.twist(rows,source.graph_phases(rows),3)
    ma = next(g for g in CLIFF if g[x|4*z]==8)
    mb = next(g for g in CLIFF if g[y|4*t]==8)
    return rows,(ma,)*4+(mb,)*4


@cache
def key(w):
    out = w
    for _ in range(4):
        out = min(out,w,w^0x88888888)
        w = ((w&0x0fff0fff)<<4)|((w&0xf000f000)>>12)
    return out


def seeds(code,tag,which):
    rows,frames = graph_data(code)
    k,first = divmod(tag,4)
    reflect,swap = divmod(first,2)
    side = []
    for i in range(8):
        h,j = divmod(i,4)
        j = 3-j if reflect else j
        h ^= swap
        side.append(4*h+(j+(k if h==0 else 0))%4)
    ans = set()
    for name in source.TESTS:
        if which=="ten" and name in ("0136","0145"):
            continue
        cut = [i for i in range(8) if str(source.LABELS[side[i]]) in name]
        for letters in product(range(4),repeat=4):
            x = sum(v<<(2*i) for v,i in zip(letters,cut))
            if not x:
                continue
            z = 0
            for b in range(16):
                if x>>b&1:
                    z ^= rows[b]
            if any((z>>(2*i))&3 for i in range(8) if i not in cut):
                continue
            w = 0
            for i in cut:
                p = (x>>(2*i)&3) | ((z>>(2*i)&3)<<2)
                w |= frames[i][p]<<(4*side[i])
            ans.add(key(w))
    return ans


@cache
def images(v):
    return Counter(sum(g[(v>>(4*i))&15]<<(4*i) for i in range(4)) for g in FIX)


@cache
def row_images(w):
    out = Counter()
    for a,c in images(w&65535).items():
        for b,d in images(w>>16).items():
            out[key(a+(b<<16))] += c*d
    assert sum(out.values())==2304
    return out


def main():
    data = json.loads((HERE/"row_barrier_gpt62astra_r2.json").read_text())
    for name,expected in [("full",7586),("ten",7970)]:
        records = data[name]
        denom = lcm(*(Fraction(t).denominator for _,_,t in records))
        total,loads = 0,Counter()
        for code,tag,t in records:
            y = Fraction(t)*denom
            assert y.denominator==1 and y>0
            y = int(y)
            total += 2304*y
            labels = seeds(code,tag,name)
            assert labels
            for w in labels:
                for v,c in row_images(w).items():
                    loads[v] += c*y
        assert max(loads.values())<=denom and total==expected*denom
        print(name,"positive families",len(records),"labels carrying positive weight",len(loads),
              "max label load",Fraction(max(loads.values()),denom),"total witness mass",expected)


if __name__=="__main__":
    main()

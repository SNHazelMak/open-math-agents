"""Sparse-row packing obstruction on the *ungauged* literal flat cycle slice."""
import sys
import json
from collections import Counter
from itertools import permutations, product
from math import ceil
from pathlib import Path
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"twisted-44-nogo-96644ba6"/"L3"))
import transport_verify_r1 as tv


def sp(a,b):
    return (((a&3)&(b>>2))^((b&3)&(a>>2))).bit_count()%2


def frames():
    result = []
    for cols in permutations(range(1,16),4):
        if not all(sp(cols[i],cols[j])==sp(1<<i,1<<j) for i in range(4) for j in range(i)):
            continue
        mat = [0]
        for col in cols:
            mat += [v^col for v in mat]
        result.append(mat)
    assert len(result)==720
    return result


def translate(q, mat):
    a = sum((mat[r]&3)<<(2*i) for i,r in enumerate(q))
    b = sum((mat[r]>>2)<<(2*i) for i,r in enumerate(q))
    return a,b


def site_perms():
    perms = []
    for k,flip,swap in product(range(4),range(2),range(2)):
        p = []
        for i in range(8):
            half,site = divmod(i,4)
            if flip:
                site = 3-site
            half ^= swap
            if half == 0:
                site = (site+k)%4
            p.append(4*half+site)
        perms.append(p)
    return perms


def canon_array(x,z):
    a = []
    for _ in range(4):
        a.extend((x+(z<<16),x+((z^0xaaaa)<<16)))
        x,z = tv.pi(x),tv.pi(z)
    return np.minimum.reduce(a)


def frequency(rows):
    if not rows:
        return Counter()
    a = np.sort(np.array(rows).reshape((len(rows),2304)),axis=0)
    mask = np.ones(a.shape,dtype=bool)
    mask[1:] = a[1:]!=a[:-1]
    labs,counts = np.unique(a[mask],return_counts=True)
    return Counter(dict(zip(map(int,labs),map(int,counts))))


def family(code, cuts, frames):
    mat = tv.matrix(code)
    a,b,c,d,_,_ = tv.twist(mat,tv.graph_phases(mat),3)
    FA = [m for m in frames if m[a+4*c]==8]
    FB = [m for m in frames if m[b+4*d]==8]
    assert len(FA)==len(FB)==48
    keep = []
    for x in range(1,65536):
        z = sum(((x&r).bit_count()%2)<<j for j,r in enumerate(mat))
        supp = frozenset(tv.LABELS[i] for i in range(8) if ((x|z)>>(2*i))&3)
        if len(supp)<=4:
            local = [((x>>(2*i))&3)+4*((z>>(2*i))&3) for i in range(8)]
            A = np.array([translate(local[:4],m) for m in FA],dtype=np.uint32)
            B = np.array([translate(local[4:],m) for m in FB],dtype=np.uint32)
            X = A[:,None,0]+(B[None,:,0]<<8)
            Z = A[:,None,1]+(B[None,:,1]<<8)
            keep.append((X,Z,supp))
    diag = sum(map(int,(~np.logical_or.reduce([x==0 for x,_,_ in keep])).flat))
    result = []
    for p in site_perms():
        permute = lambda x: sum(((x>>(2*i))&3)<<(2*j) for i,j in enumerate(p))
        allrows,tenrows = [],[]
        for X,Z,supp in keep:
            dest = {tv.LABELS[p[tv.LABELS.index(i)]] for i in supp}
            hits = [j for j,C in enumerate(cuts) if dest<=C]
            if hits:
                key = canon_array(permute(X),permute(Z))
                allrows.append(key)
                if any(tv.TESTS[h] not in ("0136","0145") for h in hits):
                    tenrows.append(key)
        result.append((frequency(allrows),frequency(tenrows)))
    return result,diag


def bound(labeled):
    # Identical families share their cost: taking just one suffices here.
    seen = set()
    unique = []
    for rec,d in labeled:
        key = tuple(sorted(d.items()))
        if key not in seen:
            unique.append((rec,d))
            seen.add(key)
    counts = [d for rec,d in unique]
    labels = sorted(set.union(*(set(d) for d in counts)))
    types = sorted(set(tuple(d[k] for d in counts) for k in labels))
    B = np.array(types)
    trial = linprog(-np.ones(len(counts)),A_ub=B,b_ub=np.ones(len(types)),
                    bounds=(0,None),method="highs")
    assert trial.success
    dual = [Fraction(float(t)).limit_denominator(10**7) for t in trial.x]
    assert min(dual)>=0
    assert all(sum(x*y for x,y in zip(row,dual) if x and y)<=1 for row in types)
    lower = sum(dual)*2304
    print("distinct target labels occurring:", len(labels),"; multiplicity vectors:",len(types))
    print("dual weight per transformed witness:",[str(x) for x in dual])
    print("certified lower bound on rows:",lower,"; integer ceiling:",ceil(lower))
    return [list(rec)+[str(y)] for (rec,d),y in zip(unique,dual) if y]


if __name__ == "__main__":
    sym = frames()
    cuts = [set(map(int,C)) for C in tv.TESTS]
    cases = {(c,):bits for c,bits in tv.SINGLES.items()} | tv.PAIRS
    out = []
    for name,code in cases.items():
        result,d = family(code,cuts,sym)
        a,b = result[0]
        print("failed orbit(s)",name,"full incidences",sum(a.values()),"full labels",len(a),
              "max multiplicity",max(a.values()),"with all physical four-site diagonals flat",d)
        assert sum(a.values())%2304==0
        out.extend([((code,k),a,b) for k,(a,b) in enumerate(result)])
    print("All 12 oriented representative cuts:")
    full = bound([(rec,a) for rec,a,b in out])
    print("Ten-orbit I0 (drop 0136 and 0145):")
    ten = bound([(rec,b) for rec,a,b in out])
    Path(__file__).with_suffix(".json").write_text(json.dumps({"full":full,"ten":ten}))

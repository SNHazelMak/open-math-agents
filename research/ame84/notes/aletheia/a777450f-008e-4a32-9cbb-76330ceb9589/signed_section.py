"""Sparse signed Gamma satisfying all twisted covariance windows on a common subalgebra."""
from collections import Counter, defaultdict
from itertools import product
from packing import FAMILY, G, PRIOR, Q, build, cv, digits, gzip, json, np
from check_extension import physical_readouts


def ids_for(A,B):
    return [f*FAMILY+a+(b<<4)+(c<<8)+(d<<12)
            for f,a,b,c,d in product((0,1),A,B,A,B) if not a&4]


def certificate(ids, cls, weights, lm, md):
    aw = {x: Q(1) if not x else weights[cls[x]] if cls[x]>=0 else Q(0) for x in ids}
    fixed = set()
    pairs = []
    for x in ids:
        f = x >> 16
        a,b,c,d = digits(x)
        r = (c^(4*f))|((d^(4*f))<<4)|(a<<8)|(b<<12)|(f<<16)
        if r&4:
            r ^= G
        assert aw[x] == aw[r]
        if r == x:
            fixed.add(x)
        if x >= r:
            continue
        u = cv.physical("G" if f else "L", digits(x))
        v = tuple(u[i] for i in (3,0,1,2,7,4,5,6))
        e = tuple(a^b for a,b in zip(u,v))
        z = tuple(e[b] for _,b in cv.PAIRS)
        assert e == cv.physical("L",z)
        phase = sum(cv.mul(a,b) for a,b in zip(u,v)) % 4
        assert phase % 2 == 0
        sign = (-1)**(phase//2 + ((v[0]^v[4])&1))
        m = Q(int(lm[np.ravel_multi_index(z,(16,)*4)]),md)
        assert m*m <= aw[x^r]
        pairs.append((x,r,x^r,sign*aw[x]*m))
    assert all(d in fixed and d for _,_,d,_ in pairs)
    diag = {d:aw[d] for d in fixed if d and aw[d]}
    border = diag.copy()
    row_abs = defaultdict(Q)
    anchor = Q(1)
    for x,r,d,t in pairs:
        a = aw[x]
        if not a:
            assert not t
            continue
        assert a > abs(t)
        h = Q(2)/(a+t)
        anchor -= h*a*a
        if t:
            diag[d] -= h*t*t
            border[d] -= h*t*a
            row_abs[d] += 2*abs(t)
            row_abs[x] = row_abs[r] = 2*abs(t)
    if not diag or min(diag.values()) <= 0:
        return None
    anchor -= sum(border[d]**2 / s for d,s in diag.items())
    margin = 1 - (sum(aw.values())-1) - max(row_abs.values(),default=Q(0))
    return anchor, margin, sum(v>0 for v in aw.values()), len(pairs), sum(t<0 for *_,t in pairs)


def main():
    cls, weights, _ = build()
    data = json.loads(gzip.decompress((PRIOR / "extended_primal.json.gz").read_bytes()))
    nums = np.array(list(map(int,data["p_num"])),np.int64)
    lm = physical_readouts("L",nums,*cv.sector())
    md = 4*int(data["p_den"])
    base = {0,2,4,6}
    choices = [base] + [base|{x^b for b in base} for x in (1,8,9)] + [set(range(16))]
    found = []
    for i,A in enumerate(choices):
        for j,B in enumerate(choices[i:],i):
            ids = ids_for(sorted(A),sorted(B))
            c = certificate(ids,cls,weights,lm,md)
            if c is not None and min(c[:2]) > 0:
                found.append((len(ids),i,j,c))
    assert found
    size,i,j,(anchor,margin,n,pairs,neg) = max(found)
    print("verified sufficient tests by quotient size:",dict(Counter(row[0] for row in found)))
    print("chosen local nibble sets:",sorted(choices[i]), sorted(choices[j]))
    print("raw order",2*size,"quotient",size,"active Gamma rows",n,
          "nonfixed quotient pairs",pairs,"negative triangles",neg)
    print("strict final Gamma Schur pivot:",anchor,"(>",Q(int(anchor*1000),1000),")")
    print("companion diagonal-dominance lower bound:",margin)
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    main()

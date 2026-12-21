"""True sector-preserving label symmetries; counts on the whole pre-zero quotient and section."""
from itertools import product
from packing import ALL, FAMILY, build, cv, np


def sources(a,b,j):
    p = []
    for off,r in ((0,a),(4,b)):
        for i in range(4):
            x = (i-r) % 4
            p.append(off+(3-x if j else x))
    return p


def full_fixed(perm):
    seen = set()
    lens = []
    for x in range(8):
        if x not in seen:
            n = 0
            while x not in seen:
                n += 1
                seen.add(x)
                x = perm[x]
            lens.append(n)
    return 16**len(lens) // (4 if any(l % 2 for l in lens) else 1)


def report(f):
    mult = []
    for u,v in product(range(4),repeat=2):
        if (u,v) > ((-u)%4,(-v)%4):
            continue
        real = not (u%2 or v%2)
        for s in ((1,-1) if real else (1,)):
            sm = sum(n * ((1,0,-1,0)[(a*u+b*v)%4]) * (s**j if real else 2*(1-j))
                     for (a,b,j),n in f.items())
            assert sm % 32 == 0
            mult.append((1 if real else 2, sm//32))
    orbits = sum(n*n for n in f.values())//32
    assert sum(m*m for _,m in mult) == orbits and sum(d*m for d,m in mult) == f[0,0,0]
    print("order", f[0,0,0], "ordered pair orbits", orbits)
    print("multiplicity-space block orders by irrep dimension:",
          [(d,sorted(m for k,m in mult if k==d)) for d in (1,2)])


def main():
    cls,_,_ = build()
    ids = ALL[(ALL & 4)==0]
    sel = (cls[ids]>=0) | (ids==0)
    w = np.empty((len(ids),8),np.int8)
    for i,(l,r) in enumerate(cv.PAIRS):
        w[:,r] = (ids>>(4*i))&15
        w[:,l] = w[:,r] ^ (4*(ids//FAMILY)).astype(np.int8)
    full, section, active = {},{},{}
    for a,b,j in product(range(4),range(4),range(2)):
        pp = sources(a,b,j)
        delta = w ^ w[:,pp]
        fix = (delta==0).all(1) | (delta==4).all(1)
        full[a,b,j] = full_fixed(pp)
        section[a,b,j] = int(fix.sum())
        active[a,b,j] = int(fix[sel].sum())
        v = w[:,pp]
        f = v[:,0] ^ v[:,2]
        assert all(np.array_equal(v[:,l]^v[:,r],f) for l,r in cv.PAIRS)
        z = sum(v[:,r].astype(int)<<(4*i) for i,(_,r) in enumerate(cv.PAIRS)) | ((f.astype(int)//4)<<16)
        z ^= ((z&4)//4)*0x4444
        assert np.array_equal(cls[z],cls[ids])
    for name,f in (("full pre-zero quotient",full),("L/G quotient",section),("L/G active face",active)):
        print(name)
        report(f)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    main()

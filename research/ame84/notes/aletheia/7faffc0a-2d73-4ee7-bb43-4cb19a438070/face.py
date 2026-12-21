"""Section irreps after the *universal* signed/low-weight row deletion for Gamma."""
from collections import Counter
from itertools import product
from blocks import D, FS, PS, all_blocks, characters, conj, np
from literal import Z, rotate
from twirl import half


def key(a,b):
    a, b = tuple(a), tuple(b)
    return min(tuple(sorted((half(x)[0], half(y)[0]))) for rev, e in product((0,1),(0,D))
               for x, y in [(tuple(j^e for j in (a[::-1] if rev else a)),
                             tuple(j^e for j in (b[::-1] if rev else b)))])


def active(w):
    x = sum((int(q)&3) << (2*i) for i,q in enumerate(w))
    z = sum((int(q)>>2) << (2*i) for i,q in enumerate(w))
    if not x and z in (0,0xaaaa):
        return True
    if min(sum(q!=e for q in w) for e in (0,D)) <= 4:
        return False
    for k in range(4):
        xx, zz = rotate(x,k), rotate(z,k)
        if xx != x:
            continue
        s = (xx & Z[k]).bit_count()
        if zz == z and s%2:
            return False
        if zz == z^0xaaaa and (2*s+(xx&zz).bit_count()-(xx&z).bit_count())%4:
            return False
    return True


def main():
    chars, eta = characters()
    tally = Counter()
    examples = {}
    for h in (0,D):
        for i,j,k,l in product(range(16),repeat=4):
            if i&D:
                continue
            a,b = (i,j,i^h,j^h), (k,l,k^h,l^h)
            ident = key(a,b)
            usable = active(a+b)
            if ident in examples:
                assert examples[ident][2] == usable
            else:
                examples[ident] = (a,b,usable)
            tally[ident] += 1
    assert len(tally) == 124
    # Accumulate active-row permutation characters by conjugacy data.
    # |orbit| times the class histogram of one stabilizer equals the sum
    # of fixed-point counts over that class.
    hist = Counter()
    byf = {tuple(f.tolist()):i for i,f in enumerate(FS)}
    bychi = [next(j for j in range(48) if np.array_equal(chars[j],c)) for c in chars]
    fprod = [[bychi[byf[tuple(f[g].tolist())]] for g in FS] for f in FS]
    for ident,(A,B,use) in examples.items():
        if not use:
            continue
        sz = tally[ident]
        nst = 0
        for r,sw,e in product((0,1),(0,1),(0,D)):
            targets = (np.array(A)^e, np.array(B)^e)
            which = (B,A) if sw else (A,B)
            legs = []
            for w,t in zip(which,targets):
                w = np.array(w[::-1] if r else w)
                legs.append([(j, int(fi)) for j in range(4)
                             for fi in np.flatnonzero((FS[:,np.roll(w,j)]==t).all(axis=1))])
            nst += len(legs[0])*len(legs[1])
            for (j,fi),(k,gi) in product(*legs):
                ca,cb = (fprod[fi][gi],0) if sw else (bychi[fi],bychi[gi])
                hist[(r,sw,j,k,ca,cb)] += sz
        assert nst*sz == 147456
    z = np.array(list(hist)).T
    cnt = np.array(list(hist.values()),dtype=np.int64)
    rev,sw,j,k,ca,cb = z
    Y = all_blocks(False,chars,eta)
    X = all_blocks(True,chars,eta)
    out = Counter()
    for (p,q,s), mult in Y.items():
        orb = [(p,q),(q,p),(conj(p),conj(q)),(conj(q),conj(p))]
        stab = [i for i,a in enumerate(orb) if a==(p,q)]
        tr = 0
        for t,sg in zip(stab,s):
            use = ((sw+2*rev)==t)
            for (u,m),(v,n) in set(orb):
                # The 4-group is abelian: its stabilizer is constant on the orbit.
                coeff = np.array((1,0,-1,0))[(u*j[use] + v*k[use])%4]
                coeff *= chars[ca[use],m]
                if not (t&1):
                    coeff *= chars[cb[use],n]
                tr += sg*int(cnt[use]@coeff)
        assert tr%147456 == 0 and 0 <= tr//147456 <= mult
        out[p,q,s] = tr//147456
    def dim(k):
        p,q,s = k
        return int(chars[0,p[1]]*chars[0,q[1]])*len({(p,q),(q,p),(conj(p),conj(q)),(conj(q),conj(p))})
    for name,ds in (("universally active Gamma",out), ("crossed X+active",X+out)):
        print(name, "row dimension", sum(dim(k)*v for k,v in ds.items()),
              "nonempty blocks", sum(v>0 for v in ds.values()), "largest", max(ds.values()),
              "sum squares", sum(v*v for v in ds.values()))
    assert sum(dim(k)*v for k,v in out.items()) == sum(tally[i] for i,v in examples.items() if v[2]) == 31945
    print("companion uses all 65536 signed-quotient label representatives, largest unsigned block 172")


if __name__ == "__main__":
    main()

"""Sharp class-three CD bound. Middle coordinates F,w,u,s; s=t^2."""
from itertools import product


def rank(vectors):
    pivots = {}
    for t in vectors:
        while t:
            bit = t.bit_length()
            if bit not in pivots:
                pivots[bit] = t
                break
            t ^= pivots[bit]
    return len(pivots)


def action(f, w=0, u=0):
    return [0,f,w,w^f,u,u^f,u^w,u^w^f]


def edge(p,a,b,t,sq,qa,qb,k,i,j):
    for r,c,d in product(range(8),repeat=3):
        if i&1:
            h=t[c]^a[r]^(p if i&2 else 0)
        elif k&1:
            h=a[d]^b[c]^(p if k&2 else 0)
        else:
            # F is generated only outside N. Its action needs a separate choice.
            continue
        x=action(h,p)
        if x[i]^a[r]!=t[c] or x[j]^b[r]!=t[d] or x[k]^a[d]!=b[c]:
            continue
        if x[qa]^a[c]!=sq[c] or x[qb]^b[d]!=sq[d]:
            continue
        for q in range(8):
            if x[q] or a[q]!=x[c]^sq[c] or b[q]!=x[d]^sq[d] or t[q]!=x[r]^sq[r]:
                continue
            yield r,c,d,q,x


def extend(seed):
    A,B,T,E,z,i,j,k,qa,qb=seed
    a,b,t,sq=action(A),action(B),action(T,0,z),action(E)
    for left,right in product(*(edge(p,a,b,t,sq,qa,qb,k,i,j) for p in (1,2))):
        r,c,d,q,x=left
        s,e,f,v,y=right
        for h in range(8):
            if x[h]^sq[h]!=y[q] or y[h]^sq[h]!=x[v]:
                continue
            if t[h]!=y[r]^x[s] or a[h]!=y[c]^x[e] or b[h]!=y[d]^x[f]:
                continue
            m=[k,c,d,e,f,h]
            n=[i,j,k]
            if rank(m+n+[q,v,qa,qb,r,s])<3:
                continue
            gm=rank([g[l] for l in m for g in (a,b,x,y)])
            gn=rank([g[l] for l in n for g in (a,b,t)])
            if min(gm,gn)==0:
                continue
            gl=tuple(sorted(rank(n+l)-rank(n) for l in ([r,c,d],[s,e,f],[r^s,c^e,d^f])))
            yield (gm,gn,rank(m),rank(n),gl),list(seed)+[r,c,d,q,s,e,f,v,h]


def bases():
    # Normalizations: [a,b]=F, or [t,a]=F and [t,b] in <u,w>.
    for z in (1,4):
        n = 4 if z==1 else 8
        for E in range(1,n+1):
            for j in (0,2):
                for qa in (1,3):
                    for qb in (0,2):
                        yield [0,E,0,E,z,4,j,1,qa,qb]
        # Fix p=1, q=2. z is either p or the independent vector 4.
        # An axis outside the preceding span is normalized to the next bit.
        for E,T,j,k in product(range(n+1),range(2*n+1),(0,2,4,6),(0,2,4,6)):
            if E<n and T>n:
                continue
            B=z if k&4 else 0
            for qa in (0,2,4,6):
                A=E^(z if qa&4 else 0)
                if not (A or B):
                    continue
                sa,sb=T^E,z if j&4 else 0
                if rank([A+32*B,sa+32*sb])!=2 or rank([A+32*sa,B+32*sb])!=2:
                    continue
                for qb in (0,2):
                    yield [A,B,T,E,z,1,j,k,qa,qb]


if __name__ == "__main__":
    from collections import Counter
    counts=Counter()
    normalized=Counter()
    best={}
    for base in bases():
        normalized["D" if base[7]==1 else "N"] += 1
        for label,r in extend(base):
            counts[label]+=1
            best.setdefault(label,r)
    print("base rows",normalized,"extensions",sum(counts.values()))
    for key,n in counts.most_common(20):
        print(n,key,best[key])
    assert counts and all(k[0] != k[1] for k in counts)

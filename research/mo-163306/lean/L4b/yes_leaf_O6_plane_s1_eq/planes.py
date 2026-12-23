"""Search equal-weight plane lifts over the L4 commutator layers."""
import sys
from pathlib import Path
from itertools import product
from collections import Counter

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "L4" / "yes_leaf_O6_plane_s1_eq"))
from search import plane, middle, words, span, lin, MASKS, screen, cost, save
from classes import Profile, tops
from search import overlap_basis


def other_actions():
    for f,s in ((4,1),(4,3),(1,4),(3,4)):
        for q,c in product(range(1,8),repeat=2):
            if q==c:
                continue
            for a,d in ((c,0),(0,c),(c,c)):
                for t in range(8):
                    r = middle(Q=q,A=a,D=d,T=t)
                    r = r[:3]+((1,2,f,s,0),r[4])
                    b = list(overlap_basis(r,3,True))
                    if len(span([16]+sum(b,[])))<32:
                        continue
                    yield r,len(b)


def build(i,p,tr):
    m = Profile(p,3)
    counts = tuple(int((m.orders(h,tr)==2).sum())*8 for h in tops(0))
    save(i,p,tr,shift=0,centre=3)
    dest = Path(f"cand_{i}.g")
    body = dest.read_text().split("\n",1)[1]
    if p[4][:2]==(1,2):
        body = body.replace("g{[1..3]}", "[g[1],g[2],g[3]*g[4]]")
    dest.write_text(f"# O6 plane. Marked counts including 1: {counts}.\n"+body,encoding="ascii")
    print(i,counts)


def selected():
    build(1,middle()+(4,20,0,0,4,20,17,10,15),(0,0,1,4,0,2,0))
    build(2,plane(T=3)+(0,1,16,1,16,0,5,0,12),(7,7,1,0,6,6,0))
    r = middle(Q=2,D=0,A=4)
    build(3,r[:3]+((1,2,1,4,0),r[4],16,0,21,0,4,18,1,6,15),(0,)*7)
    r = middle(Q=1,D=0,A=5,T=5)
    build(4,r[:3]+((1,2,3,4,0),r[4],0,5,0,1,0,7,16,13,0),(1,6,4,7,1,5,6))
    r = middle(Q=2,D=0,A=4)
    build(5,r[:3]+((1,2,1,4,0),r[4],0,0,21,0,4,2,20,2,5),(0,5,0,0,0,0,2))


def norms(rows):
    q, d1, d2, d3, t = rows[:5]
    for i in range(16):
        norm = [s ^ lin((x,y,z), i&7) for s,x,y,z in zip(q,d1,d2,d3)]
        if i&8:
            norm[-2] ^= t[-1]
        yield span(norm)


def corrections(p):
    # Collect the square of the ordered product; repeated layer bits
    # contribute their squares and later generators act on earlier tails.
    for x in range(8):
        layer = z = 0
        for i in range(3):
            if not x>>i&1:
                continue
            z ^= lin(p[i+1],layer)
            for j in list(range(i+1,3))+[i]:
                if not x>>j&1:
                    continue
                v = p[5+i] if i==j else p[8+[(0,1),(0,2),(1,2)].index((i,j))]
                for k in range(j+1,3):
                    if x>>k&1:
                        z ^= lin(p[1+k],v)
                z ^= lin(p[0],layer&v)
                layer ^= v
        yield z


def options(p, images, t4, offsets):
    q, t = p[0], p[4]
    for x in range(8):
        a = lin(p[5:11], MASKS[x])
        v = lin(p[11:], x)
        b = a ^ ((v << 1) & 16)
        shift = lin(q,v) ^ lin(t,v) ^ t4
        d = {}
        for z in range(8):
            i = 256//len(images[x]) if not a and z^offsets[x] in images[x] else 0
            j = 256//len(images[x+8]) if not b and z^offsets[x]^shift in images[x+8] else 0
            d.setdefault((i,j), set()).add(z)
        yield d


def lifts(p, images):
    # The six non-diagonal values of a binary quadratic function in
    # three variables are free; their xor gives the diagonal value.
    offsets = list(corrections(p))
    for t4 in range(8):
        op = list(options(p, images, t4, offsets))
        e0 = next(j for (i,j),z in op[0].items() if 0 in z)
        pairs = []
        for x in (1,2,3):
            out = []
            for a,b in product(op[x], op[x^7]):
                total = sum(a)+sum(b)
                if total:
                    out.append((total, a[0]+b[0], op[x][a], op[x^7][b]))
            pairs.append(out)
        for j,k,l in product(*pairs):
            if j[0]!=k[0] or k[0]!=l[0]:
                continue
            extra = j[1]+k[1]+l[1]-e0
            if not any(a[1]==extra for a in op[7]):
                continue
            seen = {0:()}
            for col in (j[2],k[2],l[2],l[3],k[3],j[3]):
                seen = {x^u:y+(u,) for x,y in seen.items() for u in col}
            for (m,n),zs in op[7].items():
                if n!=extra or zs.isdisjoint(seen):
                    continue
                a,b,c,d,e,f = seen[next(iter(zs.intersection(seen)))]
                yield (a,b,d,a^b^c,a^d^e,b^d^f,t4), (m+e0+n+256//len(images[0]),j[0])


def survey(rows):
    images = list(norms(rows))
    results = Counter()
    examples = {}
    for p in words(rows,3,True):
        stats = screen(p)
        if not stats or stats[0][0]!=4:
            continue
        results["screen"] += 1
        if len({i[0] for i in stats[2:]})==1:
            results["derived"] += 1
        if any(all(lin(p[5:11], MASKS[u]) not in (0,(lin(p[11:],u)<<1)&16)
                   for u in (x,x^7)) for x in (1,2,3)):
            continue
        results["coverage"] += 1
        sol = next(lifts(p,images),None)
        if sol:
            results["roots"] += 1
            k = cost(stats)
            if len({i[0] for i in stats[2:]})==1:
                results["both"] += 1
            examples.setdefault(k,(p[5:],sol,stats))
    print(rows[0],rows[4],results,sorted(examples.items())[:1],flush=True)


if __name__=="__main__" and "--build" in sys.argv:
    selected()
elif __name__=="__main__":
    for family in (middle,plane):
        for t in ([0,1,3,4] if family==middle else [1,2,3,4]):
            survey(family(T=t))

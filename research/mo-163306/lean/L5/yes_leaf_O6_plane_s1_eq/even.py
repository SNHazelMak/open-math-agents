"""All-even version of the E2b overlap search. Run here using py -B even.py."""
from itertools import product, combinations
from pathlib import Path
from collections import Counter
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "L4b" / "yes_leaf_O6_plane_s1_eq"))
import index4 as pc
from index4 import lin, span


def tight(d, ss):
    vals = [tuple(lin(r,x) for r in d) for x in range(64)]
    fixes = [sum(1 << x for x in range(64) if not lin(vals[x],i) and not (i&16 and x&4))
             for i in range(64)]
    hits = []
    for group in ss:
        common = fixes[0]
        for u in group:
            common &= fixes[u]
        weight = len(group)*common.bit_count()
        if weight > 64:
            return False
        if weight == 64:
            hits.append(group)
    return [set().union(*(s for s in hits if all((u&m) in l for u in s)))
            for m,l in ((48,[0]),(3,[0]),(3,[0,1]),(3,[0,2]),(3,[0,3]),(51,[0]))]==[
        span(x) for x in ([1,2],[4,32],[4,32,1],[4,32,2],[4,32,11],[0])]


def actions():
    ss = list(pc.subgroups())
    for f,s in ((1,2),(2,1),(3,1),(1,3),(1,0),(0,1),(2,2)):
        for g,h,k,l,p in product(range(4),range(4),range(1,4),range(4),range(4)):
            if any(len(span([k,l^(v&1)^a,l^(v&2)^a,p^b])) < 4
                   for v in range(4) for a,b in ((0,0),(2,3))):
                continue
            d = ((1,0,0,0,0,0),(0,2,0,0,0,0),(0,0,f,s,0,0),
                 (2,2,g,h,3,0),(l,l,0,0,p,k),(0,0,k,0,0,0))
            if tight(d,ss):
                yield d


def build(i,q,d,row,tr=(0,)*11):
    pc.tight = tight
    pc.build(i,q,d,row,tr)
    dest = Path(f"cand_{i}.g")
    dest.write_text(dest.read_text().replace("g[1]*g[2]*g[5]", "g[1]*g[2]*g[4]"),
                    encoding="ascii")


def find(n):
    rng = Random(163306)
    ds = list(actions())
    found = {}
    tally = Counter()
    for j in range(n):
        d = rng.choice(ds)
        Q = rng.randrange(4)
        q = (Q,Q,rng.randrange(4),rng.randrange(4),rng.randrange(4),0)
        if len(span((Q,q[4]))) != len(span(q[2:])) or (q[4] or Q and Q in span(q[2:])):
            continue
        for k,roots,row in pc.sample(q,d,j,4000):
            tally["pre"] += 1
            if len(set(roots[2:])) != 1 or roots[2] == roots[1]:
                continue
            tally["equal"] += 1
            key = (any(x&4 for x in row[12:]), len(span(q)), roots[0]==roots[1])
            if key not in found or found[key] > k:
                found[key] = k
                print(j,key,k,roots,q,d[2:5],row,flush=True)
    print(tally)


def selected():
    for i,q,d2,d3,d4,row in [
        (1,(3,3,3,2,1,0),(1,2),(1,0),(3,2,3),[42,56,0,11,18,40,1,8,51,40,9,27,11,47]),
        (2,(2,2,2,2,0,0),(1,3),(0,2),(3,2,2),[48,0,32,32,16,16,43,16,41,0,58,62,17,39]),
        (4,(0,)*6,(1,2),(2,0),(1,2,1),[32,0,2,0,0,16,40,40,40,43,13,20,5,37]),
        (5,(2,2,1,0,0,0),(3,1),(2,3),(1,1,2),[18,32,19,0,34,56,3,34,0,58,55,59,62,13])
    ]:
        d = ((1,0,0,0,0,0),(0,2,0,0,0,0),(0,0,*d2,0,0),
             (2,2,*d3,3,0),(d4[0],d4[0],0,0,*d4[1:]),(0,0,d4[-1],0,0,0))
        build(i,q,d,row)


if __name__ == "__main__" and "--build" in sys.argv:
    selected()
elif __name__ == "__main__":
    find(int(sys.argv[1]) if len(sys.argv)>1 else 200)

"""Linear pre-screen of module extension classes from project.g."""
from collections import Counter, defaultdict
from itertools import combinations
from json import loads
from pathlib import Path

def basis(rows):
    space = {}
    for row in rows:
        while row:
            p = row.bit_length()
            if p not in space:
                space[p] = row
                break
            row ^= space[p]
    return list(space.values())

def indices(m):
    return [i for i in range(m.bit_length()) if m >> i & 1]

def combos(rows):
    active = [(i, row) for i, row in enumerate(rows) if max(row) >= 8]
    for mask in range(1 << len(active)):
        row = [0]*21
        s = []
        for i in indices(mask):
            j, v = active[i]
            row = [x^y for x,y in zip(row,v)]
            s.append(j+1)
        yield s,row

def screen(k, rows):
    counts = Counter()
    best = {}
    for s,r in combos(rows):
        def comm(i,j):
            i,j = sorted((i,j))
            return r[6+j*(j-1)//2+i]
        def derived(gens,base):
            return basis(base + [comm(i,j) for i,j in combinations(gens,2)])
        def phi(gens,base):
            return basis(base + [r[i] for i in gens if i])
        if len(phi(range(6),derived(range(6),[1,2,4,8])))<8:
            continue
        M = [1,2,3,5]
        N = [0,1,4,5]
        m = derived(M,[1,2,4])
        n = derived(N,[1,2,4,8])
        lines = []
        for x in [[2],[3],[2,3]]:
            a = n.copy()
            for j in N:
                a.append(comm(j,x[0]) ^ (comm(j,x[1]) if len(x)>1 else 0))
            lines.append(len(basis(a))-len(n))
        hit = (len(m),len(n),12-len(phi(M,m)),11-len(phi(N,n)),tuple(sorted(lines)))
        counts[hit] += 1
        best.setdefault(hit,s)
    print(k, sum(counts.values()),[(p,best[p]) for p in counts if p[3]>=5][:5])

if __name__=="__main__":
    families = defaultdict(list)
    for line in Path(__file__).with_name("basis.txt").read_text().splitlines():
        if not line.strip():
            continue
        k,j,row = line.split(" ",2)
        families[int(k)].append(loads(row))
    for k,rows in families.items():
        if k>=3:
            screen(k,rows)

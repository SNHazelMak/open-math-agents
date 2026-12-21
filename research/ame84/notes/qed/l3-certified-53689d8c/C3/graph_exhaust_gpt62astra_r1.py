"""Exhaust I0 on two-cycle-invariant binary graphs by exact truth tables."""
from collections import Counter
from itertools import combinations, product


SITE = (0, 4, 2, 6, 1, 3, 7, 5)
TESTS = ("0246", "0127", "0235", "0134", "0367", "0123",
         "0124", "0126", "0135", "0147", "0236")
FULL = (1 << 65536)-1
TABS = [((1 << (1 << j))-1) * (FULL // ((1 << (2 << j))-1)) << (1 << j)
        for j in range(16)]
assert all(t.bit_count()==32768 for t in TABS)


def decode_half(h):
    a = [[h >> (2*i+j) & 1 for j in range(2)] for i in range(2)]
    b = [[h >> (4+i+j) & 1 for j in range(2)] for i in range(2)]
    return a, b


def congruences(h):
    a,b = decode_half(h)
    def form(M, v, w):
        return sum(M[i][j] for i,j in product(range(2),repeat=2)
                   if v>>i&1 and w>>j&1) % 2
    for v,w in product((1,2,3),repeat=2):
        if v==w: continue
        basis = [v,w]
        yield (sum(form(a,p,q) << (2*i+j)
                   for i,p in enumerate(basis) for j,q in enumerate(basis))
               | sum(form(b,basis[i],basis[j]) << (4+i+j)
                     for i,j in [(0,0),(0,1),(1,1)]))


def template(cut):
    side = [2*i+p for i,s in enumerate(SITE) if str(s) in cut for p in (0,1)]
    other = [k for k in range(16) if k not in side]
    def coeff(i,j):
        x,p = divmod(i,2)
        y,q = divmod(j,2)
        if x//4>y//4: return coeff(j,i)
        d = (y-x)%4
        if x//4!=y//4: return 14+4*d+2*p+q
        assert d != 0
        if d==2: return 7*(x//4)+4+p+q
        return 7*(x//4)+(2*p+q if d==1 else 2*q+p)
    return [[coeff(i,j) for j in other] for i in side]


def det(rows):
    D = {0:FULL}
    for row in rows:
        counts = {}
        for mask, a in D.items():
            for j,b in enumerate(row):
                if b and not (mask>>j&1):
                    m = mask | 1<<j
                    counts[m] = counts.get(m,0) ^ (a & b)
        D = {k:v for k,v in counts.items() if v}
    return D.get(255,0)


def exhaust():
    orbits = Counter(min(congruences(h)) for h in range(128))
    print("GL(2,2) classes of half-edge data:",len(orbits),"cover",sum(orbits.values()))
    templates = {t:template(t) for t in TESTS}
    def calc(t, v):
        return det([[v[k] for k in r] for r in templates[t]])
    global_cycle = calc("0246",[0]*14+TABS)
    survivors = Counter()
    candidates = []
    for h,k in product(orbits, repeat=2):
        mask = global_cycle
        v = [FULL if (h|(k<<7))>>i&1 else 0 for i in range(14)] + TABS
        factor = orbits[h]*orbits[k]
        for t in TESTS:
            if t!="0246": mask &= calc(t, v)
            survivors[t] += mask.bit_count()*factor
            if not mask: break
        if mask:
            eligible = (h|k) & 80
            candidates.append((h,k,mask.bit_count(),eligible))
            if len(candidates)<=5:
                w=(mask&-mask).bit_length()-1
                print("I0 lead half data and cross word:",h,k,w,"eligibility hint",eligible)
    print("total graphs",2**30)
    for t in TESTS: print("after",t,survivors[t])
    print("passing classes",len(candidates),"passing classes with nonzero opposite diagonal",
          sum(bool(c[-1]) for c in candidates))


if __name__ == "__main__":
    exhaust()

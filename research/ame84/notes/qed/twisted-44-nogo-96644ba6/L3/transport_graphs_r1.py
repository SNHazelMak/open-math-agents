"""Exact flatness masks for rotation-invariant F4 graph states; no amplitude optimization."""
from itertools import combinations, permutations, product
from functools import reduce
from operator import xor
import numpy as np

MULT = np.array([[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1],
                 [0, 3, 1, 2]], dtype=np.uint8)
REPS = ('0246', '0123', '0124', '0126', '0127', '0134', '0135', '0136',
        '0145', '0147', '0235', '0236', '0367')
LABELS = (0, 4, 2, 6, 1, 3, 7, 5)


def graph(vars):
    a, f, b, h, *c = vars
    amat = [None, a, f, a]
    bmat = [None, b, h, b]
    def entry(i, j):
        if i >= 4 and j < 4:
            i, j = j, i
        if i < 4 <= j:
            return c[(j-i) % 4]
        return (amat if i < 4 else bmat)[(j-i) % 4]
    return [[entry(i, j) for j in range(8)] for i in range(8)]


def invertible(A, rep):
    rows = [LABELS.index(int(i)) for i in rep]
    cols = sorted(set(range(8)) - set(rows))
    terms = [reduce(lambda x, y: MULT[x, y], (A[i][j] for i, j in zip(rows, js)))
             for js in permutations(cols)]
    return reduce(xor, terms) != 0


def search():
    v = np.indices((4,)*8, dtype=np.uint8).reshape(8, -1)
    A = graph(v)
    mask = sum(invertible(A, c).astype(np.int32) << i for i,c in enumerate(REPS))
    # Nonzero shifts on both cycles giving purely imaginary twist phase.
    admissible = np.zeros(v.shape[1], dtype=bool)
    for ga,gb in product((1,2,3), repeat=2):
        ha = MULT[v[1],ga] ^ MULT[reduce(xor,v[4:]),gb]
        hb = MULT[v[3],gb] ^ MULT[reduce(xor,v[4:]),ga]
        admissible |= (MULT[ga, ha] ^ MULT[gb, hb]) >= 2
    masks = sorted(set(map(int,mask[admissible & (mask%2==1)])),
                   key=int.bit_count, reverse=True)
    maximal = []
    for m in masks:
        if not any((s & m)==m for s in maximal):
            maximal.append(m)
    print("Flat cycle-cut imaginary-character graphs:", np.count_nonzero(admissible & (mask%2==1)))
    print("Number of maximal masks:", len(maximal))
    orbits = [frozenset(c) for c in combinations(range(8), 4) if 0 in c]
    def rep(C):
        S = set(C)
        orbit = []
        for _ in range(4):
            orbit.append(''.join(map(str,sorted(S if 0 in S else set(range(8))-S))))
            S = {LABELS[(LABELS.index(k)//4)*4+(LABELS.index(k)+1)%4] for k in S}
        return min(orbit)
    sizes = [sum(rep(C)==r for C in orbits) for r in REPS]
    assert sum(sizes)==35
    for m in sorted(maximal, key=lambda x:-sum(k for i,k in enumerate(sizes) if x>>i&1)):
        i = np.flatnonzero(admissible & (mask==m))[0]
        print("bad orbits",','.join(r for j,r in enumerate(REPS) if not m>>j&1),
              "flat cuts", sum(k for j,k in enumerate(sizes) if m>>j&1),
              "graph", ''.join(map(str,v[:,i])))
    singles = [(m, i) for i in range(1,len(REPS)) for m in masks if m==(2**len(REPS)-1) ^ (1<<i)]
    print("Single bad-orbit possibilities:", [REPS[i] for _,i in singles])
    twotwo = {r for r in REPS if len(set(map(int,r)) & set(LABELS[:4]))==2}
    print("2:2 reps", sorted(twotwo))
    print("All 2:2 simultaneously possible?", any(all(m>>REPS.index(r)&1 for r in twotwo) for m in masks))


if __name__ == '__main__':
    search()

"""Find (T,X,Y) on (Z/8)^3 with d(M)=d(N)=4, derived orders >=16, quotient C4xC2^2.
Target: T = I+2A == I mod 2 (order 4, large image); X,Y order 2 commuting with T,
with span(X-I, Y-I) of F2-rank exactly 1."""
import itertools
import time
from collections import Counter

N = 8

def mm(A, B, m=N):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % m for j in range(3)] for i in range(3)]

def madd(A, B, m=N):
    return [[(A[i][j] + B[i][j]) % m for j in range(3)] for i in range(3)]

def smul(s, A, m=N):
    return [[(s * A[i][j]) % m for j in range(3)] for i in range(3)]

I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]

def mpow(A, n):
    R = [row[:] for row in I]
    for _ in range(n):
        R = mm(R, A)
    return R

def sub_order(cols):
    seen = {(0, 0, 0)}
    fr = [(0, 0, 0)]
    while fr:
        v = fr.pop()
        for c in cols:
            w = tuple((v[i] + c[i]) % N for i in range(3))
            if w not in seen:
                seen.add(w)
                fr.append(w)
    return len(seen)

def columns(A):
    return [[A[r][c] for r in range(3)] for c in range(3)]

def f2_rank(mats):
    """F2-rank of the span of (M - I) mod 2, as images in F2^3."""
    vecs = []
    for M in mats:
        for c in range(3):
            v = tuple((M[r][c] - (1 if r == c else 0)) % 2 for r in range(3))
            vecs.append(v)
    # row reduce over F2
    rows = [list(v) for v in vecs]
    rank = 0
    used = set()
    for col in range(3):
        piv = None
        for r in range(len(rows)):
            if r not in used and rows[r][col] % 2 == 1:
                piv = r
                break
        if piv is None:
            continue
        used.add(piv)
        rank += 1
        for r in range(len(rows)):
            if r != piv and rows[r][col] % 2 == 1:
                rows[r] = [(rows[r][k] + rows[piv][k]) % 2 for k in range(3)]
    return rank

A = [[1, 1, 0], [0, 1, 0], [0, 0, 1]]
T = madd(I, smul(2, A))
assert mpow(T, 4) == I and mpow(T, 2) != I
print("T", T, "|im(T-I)|", sub_order(columns(madd(T, smul(N - 1, I)))), flush=True)

# commutant: X mod 4 commutes with A
t0 = time.time()
comm4 = []
for vals in itertools.product(range(4), repeat=9):
    X0 = [list(vals[0:3]), list(vals[3:6]), list(vals[6:9])]
    if mm(A, X0, 4) == mm(X0, A, 4):
        comm4.append(X0)
print(f"mod-4 commutant {len(comm4)} in {time.time()-t0:.1f}s", flush=True)

# lift to mod 8 and filter order 2 with nontrivial mod 2
t1 = time.time()
order2 = []
for X0 in comm4:
    for bits in range(512):
        Z = [[(bits >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
        X = [[(X0[i][j] + 4 * Z[i][j]) % N for j in range(3)] for i in range(3)]
        if X == I or mpow(X, 2) != I:
            continue
        if f2_rank([X]) == 0:
            continue
        order2.append(X)
print(f"order-2 nontrivial-mod2 in commutant: {len(order2)} in {time.time()-t1:.1f}s", flush=True)

# pairs X,Y commuting, both order 2, span rank exactly 1, images large
hits = []
dist = Counter()
for i in range(len(order2)):
    X = order2[i]
    for j in range(i, len(order2)):
        Y = order2[j]
        if mm(X, Y) != mm(Y, X):
            continue
        if f2_rank([X, Y]) != 1:
            continue
        XY = mm(X, Y)
        if mpow(XY, 2) != I:
            continue
        mp = sub_order(columns(madd(X, smul(N - 1, I))) + columns(madd(Y, smul(N - 1, I))))
        dist[mp] += 1
        if mp >= 16 and len(hits) < 5:
            hits.append((mp, X, Y))
print("pair image dist", dist, flush=True)
for h in hits:
    print("HIT", h[0])
    print(" X", h[1])
    print(" Y", h[2])

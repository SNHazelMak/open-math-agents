"""Enumerate the full commutant of T = I+2*sigma^2 in M_3(Z/8) for a
sigma-cycled C2^2 complement with large derived subgroup."""
import itertools
import time
from collections import Counter

N = 8

def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % N for j in range(3)] for i in range(3)]

def madd(A, B):
    return [[(A[i][j] + B[i][j]) % N for j in range(3)] for i in range(3)]

def smul(s, A):
    return [[(s * A[i][j]) % N for j in range(3)] for i in range(3)]

I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
S = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]
S2 = mm(S, S)

def poly(a, b, c):
    return madd(madd(smul(a, I), smul(b, S)), smul(c, S2))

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

def cols(A):
    return [[A[r][c] for r in range(3)] for c in range(3)]

def conj(M):
    return mm(mm(S, M), S2)

T = poly(1, 0, 2)  # I + 2 sigma^2
assert mpow(T, 4) == I and mpow(T, 2) != I

t0 = time.time()
# verify parametrization: X = poly(a,b,c) (a,b,c mod 4) + 4Z all commute with T
bad = 0
for a, b, c in itertools.product(range(4), repeat=3):
    for z in range(8):  # sample of Z
        Z = [[(z >> k) & 1 for k in range(3)] for _ in range(3)]
        X = madd(poly(a, b, c), smul(4, Z))
        if mm(T, X) != mm(X, T):
            bad += 1
            break
print("parametrization mismatches (sample):", bad, flush=True)

best = []
dist = Counter()
nhit = 0
# enumerate a,b,c in Z/4 and Z entries in Z/2 (9 bits)
for a, b, c in itertools.product(range(4), repeat=3):
    base = poly(a, b, c)
    for bits in range(512):
        Z = [[(bits >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
        X = madd(base, smul(4, Z))
        if mpow(X, 2) != I or X == I:
            continue
        Y = conj(X)
        if Y == X or mpow(Y, 2) != I or mm(X, Y) != mm(Y, X):
            continue
        # sigma^2(X) = X * sigma(X) so that sigma cycles x -> y -> xy
        if conj(Y) != mm(X, Y):
            continue
        # Y not in <T, X>, X not in <T>
        TX = [I, T, mpow(T, 2), mpow(T, 3)]
        if any(X == p for p in TX):
            continue
        grp = []
        for p in TX:
            for e in (0, 1):
                grp.append(mm(p, mpow(X, e)))
        if any(Y == g for g in grp):
            continue
        XI = madd(X, smul(N - 1, I))
        YI = madd(Y, smul(N - 1, I))
        mp = sub_order(cols(XI) + cols(YI))
        nhit += 1
        dist[mp] += 1
        if mp >= 16 and (not best or mp > best[0][0]):
            best.append((mp, a, b, c, bits, X, Y))
print(f"hits {nhit} in {time.time()-t0:.1f}s", flush=True)
print("M' distribution:", dist, flush=True)
for rec in best:
    print("BEST", rec[0], "abc", rec[1:4], "bits", rec[4])
    print(" X", rec[5])
    print(" Y", rec[6])

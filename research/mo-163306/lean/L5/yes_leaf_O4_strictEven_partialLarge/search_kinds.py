"""For each order-4 T-kind, enumerate its commutant and look for a sigma-cycled
C2^2 complement with |M'| >= 16."""
import itertools
import time
from collections import Counter

N = 8
I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
S = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]

def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % N for j in range(3)] for i in range(3)]

def madd(A, B):
    return [[(A[i][j] + B[i][j]) % N for j in range(3)] for i in range(3)]

def smul(s, A):
    return [[(s * A[i][j]) % N for j in range(3)] for i in range(3)]

S2 = mm(S, S)

def poly(a, b, c):
    return madd(madd(smul(a, I), smul(b, S)), smul(c, S2))

def mpow(A, n):
    R = [row[:] for row in I]
    for _ in range(n):
        R = mm(R, A)
    return R

def conj(M):
    return mm(mm(S, M), S2)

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

def kernel(T):
    """All X with TX=XT, by backtracking over the 9 entries."""
    # eq[i][j] involves variables; build list of (i,j) constraints checked when ready
    out = []
    x = [0] * 9
    def rec(p):
        if p == 9:
            out.append(tuple(x))
            return
        i, j = divmod(p, 3)
        for v in range(N):
            x[p] = v
            # check every constraint whose highest variable index is p
            ok = True
            for r in range(3):
                for c in range(3):
                    last = max(k * 3 + c for k in range(3))  # X[k][c]
                    last = max(last, max(r * 3 + k for k in range(3)))  # X[r][k]
                    if last != p:
                        continue
                    s = 0
                    for k in range(3):
                        s += T[r][k] * x[k * 3 + c] - x[r * 3 + k] * T[k][c]
                    if s % N != 0:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                rec(p + 1)
    rec(0)
    return out

def analyze(abc):
    T = poly(*abc)
    t0 = time.time()
    ker = kernel(T)
    print(f"T {abc} kernel {len(ker)} in {time.time()-t0:.1f}s", flush=True)
    dist = Counter()
    best = None
    for xt in ker:
        X = [[xt[i * 3 + j] for j in range(3)] for i in range(3)]
        if mpow(X, 2) != I or X == I:
            continue
        Y = conj(X)
        if Y == X or mpow(Y, 2) != I or mm(X, Y) != mm(Y, X) or conj(Y) != mm(X, Y):
            continue
        XI = madd(X, smul(N - 1, I))
        YI = madd(Y, smul(N - 1, I))
        mp = sub_order([[XI[r][c] for r in range(3)] for c in range(3)] +
                       [[YI[r][c] for r in range(3)] for c in range(3)])
        dist[mp] += 1
        if best is None or mp > best[0]:
            best = (mp, X, Y)
    print("  dist", dist, flush=True)
    if best:
        print("  best", best[0])
        print("  X", best[1])
        print("  Y", best[2])

for abc in [(1, 0, 2), (3, 0, 2), (3, 0, 6)]:
    analyze(abc)

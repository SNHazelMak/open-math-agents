"""Search sigma-equivariant (T, X) on (Z/8)^3."""
import itertools
import time
from collections import Counter

def matmul(A, B, m):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) % m for j in range(n)] for i in range(n)]

def madd(A, B, m):
    return [[(A[i][j] + B[i][j]) % m for j in range(len(A))] for i in range(len(A))]

def smul(s, A, m):
    return [[(s * A[i][j]) % m for j in range(len(A))] for i in range(len(A))]

def ident(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]

def pow_mat(A, k, m):
    P = ident(len(A))
    for _ in range(k):
        P = matmul(P, A, m)
    return P

def order(A, m, limit=32):
    I = ident(len(A))
    P = A
    k = 1
    while P != I and k < limit:
        P = matmul(P, A, m)
        k += 1
    return k if P == I else 0

def commute(A, B, m):
    return matmul(A, B, m) == matmul(B, A, m)

def poly(a, b, c, m, S, S2):
    I = ident(3)
    return madd(madd(smul(a, I, m), smul(b, S, m), m), smul(c, S2, m), m)

def in_group(M, gens, m):
    ords = [max(order(g, m), 1) for g in gens]
    for ex in itertools.product(*[range(o) for o in ords]):
        P = ident(len(M))
        for g, e in zip(gens, ex):
            if e:
                P = matmul(P, pow_mat(g, e, m), m)
        if P == M:
            return True
    return False

def subgroup_order(cols, m):
    seen = {(0, 0, 0)}
    frontier = [(0, 0, 0)]
    while frontier:
        v = frontier.pop()
        for c in cols:
            w = tuple((v[i] + c[i]) % m for i in range(3))
            if w not in seen:
                seen.add(w)
                frontier.append(w)
    return len(seen)

def columns(A):
    return [[A[r][c] for r in range(3)] for c in range(3)]

def main():
    m = 8
    t0 = time.time()
    S = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]
    S2 = matmul(S, S, m)
    Ts = []
    for a, b, c in itertools.product(range(m), repeat=3):
        T = poly(a, b, c, m, S, S2)
        if order(T, m) == 4:
            Ts.append(((a, b, c), T))
    print(f"order-4 T: {len(Ts)} in {time.time()-t0:.2f}s", flush=True)
    kinds = Counter()
    for abc, T in Ts:
        TI = madd(T, smul(m - 1, ident(3), m), m)
        kinds[(subgroup_order(columns(TI), m), subgroup_order(columns(matmul(TI, TI, m)), m))] += 1
    print("T kinds (|im(T-I)|, |im(T-I)^2|):", kinds, flush=True)
    half = 4
    Sinv = S2
    summaries = Counter()
    saved = []
    seen_kind = set()
    for ti, (abc, T) in enumerate(Ts):
        TI = madd(T, smul(m - 1, ident(3), m), m)
        kind = (subgroup_order(columns(TI), m), subgroup_order(columns(matmul(TI, TI, m)), m))
        if kind in seen_kind:
            continue
        seen_kind.add(kind)
        nhit = 0
        for vals in itertools.product(range(half), repeat=9):
            A = [list(vals[0:3]), list(vals[3:6]), list(vals[6:9])]
            X = madd(ident(3), smul(2, A, m), m)
            if not commute(X, T, m):
                continue
            Y = matmul(matmul(S, X, m), Sinv, m)
            if Y == X or not commute(X, Y, m) or order(X, m) != 2:
                continue
            if matmul(matmul(S, Y, m), Sinv, m) != matmul(X, Y, m):
                continue
            if in_group(Y, [T, X], m) or in_group(X, [T], m):
                continue
            XI = madd(X, smul(m - 1, ident(3), m), m)
            YI = madd(Y, smul(m - 1, ident(3), m), m)
            mp = subgroup_order(columns(XI) + columns(YI), m)
            np_ = subgroup_order(columns(TI), m)
            summaries[(mp, np_, kind)] += 1
            nhit += 1
            if len(saved) < 6 and (mp, np_) not in [(s[0], s[1]) for s in saved]:
                saved.append((mp, np_, abc, X, Y, T))
        print(f"  kind {kind} abc {abc} hits {nhit} elapsed {time.time()-t0:.1f}s", flush=True)
    print("summaries:", summaries, flush=True)
    for rec in saved:
        print("SAVE", rec[0], rec[1], rec[2])
        print(" T", rec[5])
        print(" X", rec[3])
        print(" Y", rec[4])

if __name__ == "__main__":
    main()

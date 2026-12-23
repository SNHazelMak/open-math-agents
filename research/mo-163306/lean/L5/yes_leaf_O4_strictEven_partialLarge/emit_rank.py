"""Emit one (T,X,Y) with |M'|=|N'|=64, d(M)=d(N)=4, quotient C4xC2^2."""
import itertools

N = 8

def mm(A, B, m=N):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % m for j in range(3)] for i in range(3)]

def madd(A, B):
    return [[(A[i][j] + B[i][j]) % N for j in range(3)] for i in range(3)]

def smul(s, A):
    return [[(s * A[i][j]) % N for j in range(3)] for i in range(3)]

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
    rows = []
    for M in mats:
        for c in range(3):
            rows.append([(M[r][c] - (1 if r == c else 0)) % 2 for r in range(3)])
    rank, used = 0, set()
    for col in range(3):
        piv = next((r for r in range(len(rows)) if r not in used and rows[r][col] == 1), None)
        if piv is None:
            continue
        used.add(piv)
        rank += 1
        for r in range(len(rows)):
            if r != piv and rows[r][col] == 1:
                rows[r] = [(rows[r][k] + rows[piv][k]) % 2 for k in range(3)]
    return rank

A = [[1, 1, 0], [0, 1, 0], [0, 0, 1]]
T = madd(I, smul(2, A))
Tpows = [I, T, mpow(T, 2), mpow(T, 3)]

comm4 = []
for vals in itertools.product(range(4), repeat=9):
    X0 = [list(vals[0:3]), list(vals[3:6]), list(vals[6:9])]
    if mm(A, X0, 4) == mm(X0, A, 4):
        comm4.append(X0)

order2 = []
for X0 in comm4:
    for bits in range(512):
        Z = [[(bits >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
        X = [[(X0[i][j] + 4 * Z[i][j]) % N for j in range(3)] for i in range(3)]
        if X == I or mpow(X, 2) != I or f2_rank([X]) == 0:
            continue
        if any(X == p for p in Tpows):
            continue
        order2.append(X)
print("order2", len(order2), flush=True)

found = None
for i in range(len(order2)):
    X = order2[i]
    grp = [mm(p, mpow(X, e)) for p in Tpows for e in (0, 1)]
    for j in range(i + 1, len(order2)):
        Y = order2[j]
        if mm(X, Y) != mm(Y, X) or f2_rank([X, Y]) != 1:
            continue
        if any(Y == g for g in grp):
            continue
        mp = sub_order(columns(madd(X, smul(N - 1, I))) + columns(madd(Y, smul(N - 1, I))))
        if mp == 64:
            found = (X, Y)
            break
    if found:
        break
print("FOUND", found is not None, flush=True)
if found:
    print("T", T)
    print("X", found[0])
    print("Y", found[1])

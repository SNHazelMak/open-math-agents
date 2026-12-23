"""Independent small-group checks. Run from g20 with python -B Lop_ver1_check.py."""

import ast
import gzip
import os
import re
from collections import Counter
from itertools import product
from pathlib import Path


def primitive(p, n):
    g = next(g for g in range(2, p) if len({pow(g, i, p) for i in range(p-1)}) == p-1)
    return [pow(g, n*i, n) for i in range(p-1)]


def extraspecial(p, carry, expected):
    # Coordinates x^a y^b z^c, [x,y] = z, x^p = z^carry, y^p = z^p = 1.
    coords = list(product(range(p), repeat=3))
    index = {g: i for i, g in enumerate(coords)}
    M = [[index[(a+h) % p, (b+j) % p, (c+k-b*h+carry*((a+h)//p)) % p]
          for h, j, k in coords] for a, b, c in coords]
    X, Y, Z = p*p, p, 1
    N = p**(1+carry)
    T = primitive(p, N)
    A = range(p**3)
    P = []
    for g in A:
        row = [0]
        for _ in range(N):
            row.append(M[row[-1]][g])
        assert row[N] == 0
        P.append(row)
    inv = [row[N-1] for row in P]

    def comm(g, h):
        return M[inv[M[h][g]]][M[g][h]]

    def is_auto(F):
        return len(set(F)) == len(A) and all(
            F[M[g][s]] == M[F[g]][F[s]] for g in A for s in (X, Y))

    def word(x, y, z):
        return [M[M[P[x][a]][P[y][b]]][P[z][c]] for a, b, c in coords]

    assert comm(X, Y) == Z
    for s in (X, Y):
        assert all(M[M[g][h]][s] == M[g][M[h][s]] for g in A for h in A)
    assert is_auto(word(inv[X], inv[Y], Z)) == (carry == 0)
    assert not is_auto(word(X, Y, inv[Z]))
    forward = 0
    for i, j, k in product(range(p-1), repeat=3):
        F = word(P[X][T[i]], P[Y][T[j]], P[Z][T[k]])
        admissible = (not carry or i == k) and (i+j) % (p-1) == k
        assert is_auto(F) == admissible
        forward += int(admissible and any((i, j, k)))

    total = 0
    orders = Counter()
    corrections = 0
    for x, y in product(A, repeat=2):
        z = comm(x, y)
        if not z or P[x][p] != P[z][carry] or P[y][p] != 0:
            continue
        F = word(x, y, z)
        assert is_auto(F)
        total += 1
        a, b = X, Y
        for order in range(1, p):
            a, b = F[a], F[b]
            if (a, b) == (X, Y):
                break
        if (a, b) != (X, Y) or order == 1 or (p-1) % order:
            continue
        orders[order] += 1
        # Use a brute-force eigenbasis in the quotient, then adjust all lifts.
        v = next(i for i, s in enumerate(T) if F[Z] == P[Z][s])
        basis = []
        for g in range(p, len(A), p):
            if basis and not comm(g, basis[0][0]):
                continue
            w = next((i for i, s in enumerate(T) if F[g]//p == P[g][s]//p), None)
            if w is None:
                continue
            for lift in range(g, g+p):
                err = M[inv[P[lift][T[w]]]][F[lift]]
                assert err < p
                if w == v:
                    assert not err
                    u = 0
                else:
                    u = -err * pow(T[v]-T[w], -1, p) % p
                corrections += int(u != 0)
                adjusted = M[lift][u]
                assert F[adjusted] == P[adjusted][T[w]]
                assert not P[adjusted][p] or v == w
            basis.append((adjusted, w))
            if len(basis) == 2:
                break
        (a, i), (b, j) = basis
        assert v == (i+j) % (p-1) and any((i, j, v))
        # Reconstruct on the original generators by looking up their normal forms.
        for target in (X, Y):
            h, k = next((h, k) for h, k in product(range(p), repeat=2)
                        if M[P[a][h]][P[b][k]]//p == target//p)
            c = M[inv[M[P[a][h]][P[b][k]]]][target]
            assert M[M[P[a][h*T[i] % N]][P[b][k*T[j] % N]]][P[c][T[v]]] == F[target]
    assert (total, sum(orders.values())) == expected
    print("order", p**3, "exponent", N, "diagonal", forward, "Aut", total,
          "recovered by order", dict(sorted(orders.items())), "adjustments", corrections)


def mixed():
    # [x,y]=z^p, x^p=z, y^p=u; central z,u,v of orders p^2,p,p.
    p = 5
    N = p**3
    T = primitive(p, N)
    A = list(product(range(p), range(p), range(p*p), range(p), range(p)))
    identity = A[0]
    gens = [tuple(int(i == j) for j in range(5)) for i in range(5)]
    x, y, z, u, v = gens

    def mul(g, h):
        a, b, c, d, e = g
        i, j, k, l, m = h
        return ((a+i) % p, (b+j) % p, (c+k-p*b*i+(a+i)//p) % (p*p),
                (d+l+(b+j)//p) % p, (e+m) % p)

    def power(g, n):
        a, b, c, d, e = g
        return (a*n % p, b*n % p, (c*n-p*b*a*(n*(n-1)//2)+a*n//p) % (p*p),
                (d*n+b*n//p) % p, e*n % p)

    assert all(mul(g, power(g, -1)) == identity for g in A)
    assert all(mul(mul(g, h), k) == mul(g, mul(h, k)) for g in A for h in gens for k in gens)
    xp, yp, vp = mul(x, y), mul(y, z), mul(v, power(z, p))
    zp, up = power(xp, p), power(yp, p)
    assert zp == mul(z, u) and up == mul(u, power(z, p))
    # Proper intermediate B=<zp,up>; lifts xp,yp,vp have weights 1,0,2.
    F = {}
    for a, b, c, d, e in A:
        def normal(s, t):
            return mul(mul(mul(power(xp, a*s), power(yp, b)), power(vp, e*t)),
                       mul(power(zp, c*s), power(up, d)))
        F[normal(1, 1)] = normal(T[1], T[2])
    assert set(F) == set(F.values()) == set(A)
    assert all(F[mul(g, h)] == mul(F[g], F[h]) for g in A for h in gens)
    assert all(F[F[F[F[g]]]] == g for g in A) and F[F[xp]] != xp
    Z = [g for g in A if g[:2] == (0, 0)]
    projections = {}
    for g in Z:
        parts = []
        for i in range(p-1):
            h, proj = g, identity
            for k in range(p-1):
                proj = mul(proj, power(h, pow(p-1, -1, N)*T[-i*k % (p-1)]))
                h = F[h]
            assert F[proj] == power(proj, T[i])
            parts.append(proj)
        assert mul(mul(parts[0], parts[1]), mul(parts[2], parts[3])) == g
        projections[g] = parts
    corrections = 0
    for w, base in enumerate((y, mul(x, y))):
        for central in Z:
            lift = mul(base, central)
            err = mul(power(lift, -T[w]), F[lift])
            assert projections[err][w] == identity
            new = lift
            for i, part in enumerate(projections[err]):
                if i != w:
                    new = mul(new, power(part, pow(T[w]-T[i], -1, N)))
            assert F[new] == power(new, T[w])
            corrections += int(new != lift)
    print("mixed", len(A), "B", p**3, "Z", len(Z), "order 4, adjustments", corrections)


def negative_controls():
    # Decode only the power and commutator constants in these special presentations.
    path = (Path(os.environ['LOCALAPPDATA']) / 'GAP-4.16.1' / 'runtime' / 'opt'
            / 'gap-4.16.1' / 'pkg' / 'smallgrp' / 'small2' / 'sml729.z.gz')
    with gzip.open(path, 'rt') as data:
        codes = ast.literal_eval(re.search(r'SMALL_GROUP_LIB\[ 729 \] :=\s*(\[.*?\]);',
                                           data.read(), re.S)[1])
    assert len(codes) == 504
    keys = [(i, i) for i in range(5)] + [(i, j) for i in range(6) for j in range(i+1, 6)]
    for index, d, expected in [(135, 3, 3**10), (467, 4, 3**9)]:
        r = 6-d
        V = list(product(range(3), repeat=d))
        Z = list(product(range(3), repeat=r))
        code = codes[index-1]
        tail = code >> len(keys)
        rel = {}
        for bit, (i, j) in enumerate(keys):
            k = 0
            if (code >> bit) & 1:
                tail, k = divmod(tail, 729)
            assert k < len(Z) and (not k or j < d)
            rel[i, j] = Z[k]
        assert not tail

        def lin(cols, x):
            return tuple(sum(a*b for a, b in zip(x, row)) % 3 for row in zip(*cols))

        def bracket(a, b):
            return lin([rel[i, j] for i in range(d) for j in range(i+1, d)],
                       [a[i]*b[j]-a[j]*b[i] for i in range(d) for j in range(i+1, d)])

        # The bracket has trivial radical and its values span Z. Cubes factor
        # linearly through V because all commutators have order dividing three.
        B = {(x, y): bracket(x, y) for x in V for y in V}
        assert all(any(B[x, y] != Z[0] for y in V) for x in V[1:])
        assert set(B.values()) == set(Z)
        powers = [rel[i, i] for i in range(d)]
        fibres = {c: [x for x in V if lin(powers, x) == c] for c in Z}
        count = 0
        for cols in product(Z[1:], repeat=r):
            beta = {x: lin(cols, x) for x in Z}
            if len(set(beta.values())) != len(Z):
                continue
            choices = [fibres[beta[c]] for c in powers]
            for images in product(*choices):
                if not all(B[images[i], images[j]] == beta[rel[i, j]]
                           for i in range(d) for j in range(i+1, d)):
                    continue
                assert len({lin(images, v) for v in V}) == len(V)
                count += 1
        # Each pair of induced maps allows an arbitrary central shift of each lift.
        assert count*len(Z)**d == expected
        print("729", index, "induced pairs", count, "Aut", expected)


for prime, counts in [(3, [(432, 45), (54, 9)]), (5, [(12000, 2775), (500, 75)]),
                      (7, [(98784, 29645), (2058, 245)])]:
    for k, pair in enumerate(counts):
        extraspecial(prime, k, pair)
mixed()
negative_controls()
print("PASS")

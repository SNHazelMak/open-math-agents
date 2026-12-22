"""Sparse coefficient-span tests; no Hermiticity, positivity or numerical ranks."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement as multisets, permutations
from math import isqrt

P = 2013265921
I = pow(31, (P - 1) // 4, P)
assert pow(I, 2, P) == P - 1


def reconstruct(x, p=P):
    a, b, u, v = p, x % p, 0, 1
    bound = isqrt(p // 2)
    while b > bound:
        q = a // b
        a, b, u, v = b, a - q*b, v, u - q*v
    assert 0 < abs(v) <= bound and (b-x*v) % p == 0
    return Fraction(b, v)


def axpy(a, b, t, p):
    for k, c in b.items():
        x = a.get(k, 0) + t*c
        if p:
            x %= p
        if x:
            a[k] = x
        else:
            a.pop(k, None)


def span(rows, target, p=P):
    piv = {}
    for j, source in enumerate([*rows, target]):
        row, proof = {}, {j: 1}
        axpy(row, source, 1, p)
        while row:
            k = max(row)
            if k not in piv:
                if j == len(rows):
                    return len(piv), None
                scale = pow(row[k], -1, p) if p else Fraction(1, row[k])
                a, b = {}, {}
                axpy(a, row, scale, p)
                axpy(b, proof, scale, p)
                piv[k] = a, b
                break
            a, b = piv[k]
            axpy(proof, b, -row[k], p)
            axpy(row, a, -row[k], p)
        else:
            if j == len(rows):
                assert proof.pop(j) == 1
                weights = {k: reconstruct(-c, p) if p else -c for k, c in proof.items()}
                check = {}
                for k, w in weights.items():
                    axpy(check, rows[k], w, 0)
                assert check == target
                return len(piv), weights


def site_rows(n, d, m):
    """Party-averaged closed contractions, sewing differences and rank identities."""
    pi = list(permutations(range(m)))
    mult = [[pi.index(tuple(a[i] for i in b)) for b in pi] for a in pi]
    acts = [tuple(mult[a][mult[i][b]] for i in range(len(pi)))
            for a in range(len(pi)) for b in range(len(pi))]
    canon = {}
    for a in multisets(range(len(pi)), n):
        if a not in canon:
            for g in acts:
                canon[tuple(sorted(g[i] for i in a))] = a
    rows = {}
    for a in sorted(set(canon.values())):
        for i in range(m):
            for j in range(m):
                h = sum(pi[k][i] == j for k in a)
                if 2*h < n or h == n:
                    continue
                b = []
                for k in a:
                    f = list(pi[k])
                    r = f.index(j)
                    f[i], f[r] = f[r], f[i]
                    b.append(pi.index(tuple(f)))
                b = canon[tuple(sorted(b))]
                row = Counter({a: d**(n-h)})
                row[b] -= 1
                rows.setdefault(tuple(sorted(row.items())), ("sew", a, i, j))
        if m == d+1:
            for k in set(a):
                other = list(a)
                other.remove(k)
                row = Counter()
                for j, f in enumerate(pi):
                    inv = sum(x > y for t, x in enumerate(f) for y in f[t+1:])
                    row[canon[tuple(sorted([*other, j]))]] += (-1)**inv
                row = {k: x for k, x in row.items() if x}
                if row:
                    rows.setdefault(tuple(sorted(row.items())), ("alt", tuple(other)))
    return len(set(canon.values())), rows, {(0,)*n: 1}


def controls():
    import json
    print("field", P, "i =", I)
    for n, d in [(7, 2), (4, 3)]:
        for m in range(1, d+2):
            size, data, target = site_rows(n, d, m)
            rows = list(map(dict, data))
            r, w = span(rows, target)
            rq, wq = span(rows, target, 0)
            assert r == rq and (w is None) == (wq is None)
            print((n, d, m), "coordinates", size, "rows", len(rows),
                  "rank", r, "augmented", r+int(w is None))
            assert (w is not None) == (n == 7 and m == 3)
            if w is not None:
                meta = list(data.values())
                cert = [[str(c), *meta[k]] for k, c in sorted(w.items())]
                print("lifted", len(cert), "nonzero coefficients")
                with open("control.json", "w") as f:
                    json.dump(cert, f, indent=1)


if __name__ == "__main__":
    controls()

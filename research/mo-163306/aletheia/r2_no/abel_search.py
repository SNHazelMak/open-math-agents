# Search abelian data (D, tau, mu1, mu2, s1, s2) for the reduced problem of Lemma 5/Prop 6:
#   Nb = <D,t | 4t = tau>, Mb = <D,u1,u2 | 2u1=mu1, 2u2=mu2>,
#   A_i = <D,t,u | s_i = 0, 4t = tau, 2u = mu_i>  (mu3 = mu1+mu2, s3 = s1+s2)
# Report data with Mb ~ Nb and A1 ~ A2 ~ A3 (s1,s2 independent involutions of D).
import itertools, sys
from functools import lru_cache

def snf_invariants(rows, ncols):
    # elementary divisors of Z^ncols / rowspace(rows), returned as sorted tuple of 2-powers >1
    A = [list(r) for r in rows]
    m = len(A); n = ncols
    invs = []
    r0 = 0; c0 = 0
    while r0 < m and c0 < n:
        # find nonzero pivot with minimal abs value in submatrix
        piv = None
        for i in range(r0, m):
            for j in range(c0, n):
                if A[i][j] != 0 and (piv is None or abs(A[i][j]) < abs(A[piv[0]][piv[1]])):
                    piv = (i, j)
        if piv is None:
            break
        i, j = piv
        A[r0], A[i] = A[i], A[r0]
        for row in A:
            row[c0], row[j] = row[j], row[c0]
        while True:
            p = A[r0][c0]
            done = True
            for i in range(r0 + 1, m):
                q = A[i][c0] // p
                if q:
                    A[i] = [a - q * b for a, b in zip(A[i], A[r0])]
                if A[i][c0] != 0:
                    done = False
            for j in range(c0 + 1, n):
                q = A[r0][j] // p
                if q:
                    for row in A:
                        row[j] -= q * row[c0]
                if A[r0][j] != 0:
                    done = False
            if done:
                # check divisibility of rest
                bad = None
                for i in range(r0 + 1, m):
                    for j in range(c0 + 1, n):
                        if A[i][j] % p != 0:
                            bad = i
                            break
                    if bad is not None:
                        break
                if bad is None:
                    break
                A[r0] = [a + b for a, b in zip(A[r0], A[bad])]
                continue
            # move smallest to pivot
            piv = None
            for i in range(r0, m):
                if A[i][c0] != 0 and (piv is None or abs(A[i][c0]) < abs(A[piv[0]][piv[1]])):
                    piv = (i, c0)
            for j in range(c0, n):
                if A[r0][j] != 0 and (piv is None or abs(A[r0][j]) < abs(A[piv[0]][piv[1]])):
                    piv = (r0, j)
            i, j = piv
            A[r0], A[i] = A[i], A[r0]
            for row in A:
                row[c0], row[j] = row[j], row[c0]
        invs.append(abs(A[r0][c0]))
        r0 += 1; c0 += 1
    free = n - len(invs)
    assert free == 0, "infinite group"
    return tuple(sorted(x for x in invs if x != 1))

def run(es):
    r = len(es)
    D = list(itertools.product(*[range(2 ** e) for e in es]))
    D2 = [d for d in D if all((2 * x) % (2 ** e) == 0 for x, e in zip(d, es)) and any(d)]
    diag = [[(2 ** es[i] if j == i else 0) for j in range(r)] for i in range(r)]
    def add(a, b):
        return tuple((x + y) % (2 ** e) for x, y, e in zip(a, b, es))
    def neg(a):
        return tuple((-x) % (2 ** e) for x, e in zip(a, es))
    @lru_cache(None)
    def Ninv(tau):
        rows = [row + [0] for row in diag] + [list(neg(tau)) + [4]]
        return snf_invariants(rows, r + 1)
    @lru_cache(None)
    def Minv(m1, m2):
        rows = [row + [0, 0] for row in diag] + [list(neg(m1)) + [2, 0], list(neg(m2)) + [0, 2]]
        return snf_invariants(rows, r + 2)
    @lru_cache(None)
    def Ainv(s, tau, mu):
        rows = [row + [0, 0] for row in diag] + [list(s) + [0, 0], list(neg(tau)) + [4, 0], list(neg(mu)) + [0, 2]]
        return snf_invariants(rows, r + 2)
    hits = 0; mn = 0
    for tau in D:
        nt = Ninv(tau)
        for m1, m2 in itertools.product(D, D):
            if Minv(m1, m2) != nt:
                continue
            mn += 1
            m3 = add(m1, m2)
            for s1, s2 in itertools.permutations(D2, 2):
                s3 = add(s1, s2)
                a1 = Ainv(s1, tau, m1)
                if a1 == Ainv(s2, tau, m2) == Ainv(s3, tau, m3):
                    hits += 1
                    if hits <= 5:
                        print("HIT", es, "tau", tau, "mu", m1, m2, "s", s1, s2, "N", nt, "A", a1)
    print("type", es, "M~N data", mn, "hits", hits)
    sys.stdout.flush()

if __name__ == "__main__":
    types = [(1, 1), (2, 1), (1, 1, 1), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1), (4, 1), (3, 2), (3, 1, 1), (2, 2, 1), (2, 1, 1, 1)]
    for es in types:
        run(es)

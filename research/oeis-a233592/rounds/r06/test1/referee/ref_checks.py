"""Referee's independent exact checks for r06/test1 (C1-C6 identities, C2 lemma)."""
import random
import sys
from fractions import Fraction as F
from math import gcd, prod
import sympy as sp

random.seed(20261222)


def lean_rows(word):
    # Lean H1 continuants: A0=1,B0=0,C0=0,D0=1; A'=A w+B, B'=A w, C'=C w+D, D'=C w
    A, B, C, D = 1, 0, 0, 1
    hist = [(A, B, C, D)]
    for w in word:
        A, B, C, D = A*w+B, A*w, C*w+D, C*w
        hist.append((A, B, C, D))
    return hist


def mat(I):
    # [[X,Y],[P,Q]] = [[1,0],[1,1]] * prod [[d,d],[1,0]]  (row-vector recursion)
    x, y, P, Q = 1, 0, 1, 1
    for d in I:
        x, y, P, Q = d*x+y, d*x, d*P+Q, d*P
    return x, y, P, Q


def check_C1(trials=4000):
    bad = 0
    for _ in range(trials):
        L = random.randint(5, 11)
        a = random.randint(1, 30)
        word = [a]
        for _ in range(L-1):
            word.append(word[-1] + random.choice([0, 0, 1, 2, 5, 13]))
        s = word[-1]
        hist = lean_rows(word)
        A, B, C, D = hist[L]
        Ap, Bp, Cp, Dp = hist[L-1]
        E = A*D + B*C
        G = 2*B*D
        Hl = 2*A*C
        dl = abs(A*D - B*C)
        t = F(G, dl)
        q = Hl*t/(E+dl)
        # radicand equation solved for k (rational)
        k = F(A*(A*t+2*B), C*(C*t+2*D))
        if L % 2:
            I, Bb = word[1:L-1], 0
        else:
            I, Bb = word[2:L-1], word[1]
        X, Y, P, Q = mat(I)
        p = prod(I)
        S = s*P + Q
        W = s*X + Y
        assert Y*P - X*Q == p
        # H symbolic: use H=1 scaling (identity homogeneous of degree 2 in H)
        Hh = 1 if L % 2 else a
        lam = Hh*(Bb + F(X, P))
        z = F(Hh*p, P)
        norm = lam*(lam*S + 2*z)/S
        assert lam*S == Hh*(Bb*S + W) - z
        if L % 2:
            ok = (norm == F(a*a)/k)          # a^2/(u j^2) with H=j=1
        else:
            ok = (norm == k*Bb*Bb)
        ok = ok and (q == 2*lam*S/z) and (t == F(2*s*Ap*Cp, abs(Ap*Dp-Bp*Cp)))
        if not ok:
            bad += 1
    print("C1 identity (odd: a^2/k, even: kB^2) and q=2 lam S/z on", trials, "random Lean words; failures", bad)
    assert bad == 0


def check_symbolic_n3():
    c, d, e, H, B, s = sp.symbols('c d e H B s', positive=True)
    X, Y, P, Q = mat([c, d, e])
    X, Y, P, Q = map(sp.expand, (X, Y, P, Q))
    p = c*d*e
    z = H*p/P
    assert sp.simplify(z*d*(c+1)*(e+1) - (H*d - z)*c*e) == 0
    lam = H*(B + X/P)
    assert sp.simplify(lam - (H*(B+1) - z*(e+1)/(c*e))) == 0
    assert sp.expand(s*P+Q - ((s+1)*P - d*(c+1))) == 0
    print("symbolic n=3: X,Y,P,Q =", sp.factor(X), sp.factor(Y), sp.expand(P), sp.factor(Q))


def vp(x, l):
    x = F(x)
    if x == 0:
        return 10**9
    n, m = x.numerator, x.denominator
    e = 0
    while n % l == 0:
        n //= l; e += 1
    while m % l == 0:
        m //= l; e -= 1
    return e


def sqfree(n):
    return all(e == 1 for e in sp.factorint(n).values())


def check_C2(maxd=14, maxH=40):
    cases = sqf = deep = 0
    for c in range(1, maxd+1):
        for d in range(1, maxd+1):
            for e in range(1, maxd+1):
                X, Y, P, Q = mat([c, d, e])
                p = c*d*e
                for H in range(1, maxH+1):
                    if (H*p) % P:
                        continue
                    z = H*p//P
                    for B in range(0, 4):
                        for s in range(1, 6):
                            lam = H*(B + F(X, P))
                            S = s*P + Q
                            nm = lam*(lam*S + 2*z)/S
                            cases += 1
                            # valuation claim at every prime with ord d > ord z
                            for l in sp.primefactors(d):
                                D, Z = vp(d, l), vp(z, l)
                                if D > Z:
                                    U = vp(c+1, l)
                                    assert vp(lam, l) == Z-D-U
                                    assert vp(S, l) == D+U
                                    assert vp(lam*S+2*z, l) == Z
                                    assert vp(nm, l) == 2*(Z-D-U)
                                    deep += 1
                            if sqfree(nm.denominator):
                                sqf += 1
                                assert z % d == 0, (c, d, e, H, B, s)
    print("C2 lemma: cases", cases, "squarefree-denominator cases", sqf,
          "prime-level valuation checks", deep, "all satisfy d|z")


if __name__ == "__main__":
    check_symbolic_n3()
    check_C1()
    check_C2()

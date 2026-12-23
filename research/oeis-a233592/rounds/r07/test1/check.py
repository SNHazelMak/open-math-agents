"""Exact unit-contact array tests. Run with python -B check.py."""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt, lcm
from pathlib import Path


def corpus():
    base = Path(__file__).resolve().parents[2] / "r01" / "B-chain"
    for path in sorted(base.glob("bs_L*.txt")):
        for line in path.read_text().splitlines()[1:]:
            if line.startswith("("):
                word, q, power, a = literal_eval(line)
                A, B, C, D = a, a, 1, 0
                for b in word[:-1]:
                    A, B, C, D = A*b+B, A*b, C*b+D, C*b
                t = word[-1]
                k = F(A*(A*t+2*B), C*(C*t+2*D))
                assert k.denominator == 1 and a > word[0]
                yield [a] + word, k, q, power


def root(x):
    v = F(isqrt(x.numerator), isqrt(x.denominator))
    assert v*v == x
    return v


def array(b, k, q, stop):
    T, Q = q*(q+4), q+2
    R = root(T/k)
    A, C, B, D, P = 1, 0, b[0], 1, 1
    W, H, s = {}, {}, {}
    for i in range(1, len(b)+1):
        norm = abs(B*B-k*D*D)
        mixed = (-1)**(i-1)*(A*B-k*C*D)
        s[i] = (Q-R*mixed/P)/2
        row = W[i] = {0: F(B*C+A*D, P)}
        row[1] = (Q*row[0]-R*(A*B+k*C*D)/P)/2
        H[i] = h = lcm(row[0].denominator, s[i].denominator)
        assert h == lcm(row[0].denominator, row[1].denominator)
        for n in range(1, stop+1):
            row[n+1] = Q*row[n]-row[n-1]
        if i >= 2:
            lam = R*norm/(2*P*b[i-1])
            assert s[i-1] == Q-s[i]-b[i-1]*prev_lam
            assert b[i-1]*prev_lam*lam == s[i]*(Q-s[i])-1
            for n in range(stop+1):
                assert lam*(W[i-1][n]-row[n]) == row[n+1]-s[i]*row[n]
        prev_lam = R*norm/(2*P*b[i-1])
        for n in range(1, stop+1):
            assert row[n] > 0 and (h*row[n]).denominator == 1
            assert row[n+1]*row[n-1]-row[n]**2 == s[i]*(Q-s[i])-1
            if row[n] < 1:
                w, d = h*row[n], h*(row[n+1]-row[n-1])
                assert 0 < w < h and d.denominator == 1
                assert (h*(Q-2*s[i]))**2-d*d == T*(h*h-w*w)
        if i < len(b):
            A, C, B, D = B, D, b[i]*B+b[i-1]*A, b[i]*D+b[i-1]*C
            P *= b[i-1]
    for i in range(2, len(b)):
        for n in range(stop+1):
            assert ((W[i][n]-W[i-1][n])*(W[i+1][n]-W[i][n])
                    == b[i]*(W[i][n]**2-1))
    return W, H, s


if __name__ == "__main__":
    counts = Counter()
    for b, k, q, power in corpus():
        W, H, s = array(b, k, q, power+1)
        L = len(b)-1
        assert W[L][power] == W[L][power+1] == 1 and s[L] == 1
        v, d, t = b[-3:]
        g, z = q-t, q-t+1
        h = t-d*z
        assert 0 < h*(v+1) < t
        h0 = W[L-2][0].denominator
        f0, f1 = 0, 1
        for _ in range(power):
            f0, f1 = f1, (g+2)*f1-f0
        assert H[L-2] == t//gcd(t, d*g)
        assert h0 == H[L-2]//gcd(H[L-2], f1)
        assert v+1 < h0*g*f1
        C0, A0, B0, V0 = (W[i][0] for i in range(L-3, L+1))
        assert V0 == B0 + d*(B0+A0+(A0-C0)/v)
        if power == 2:
            assert A0 == 1+h*z+F(h*g*(g+3), t)
            if L == 5:
                a, p, m = b[:3]
                B = F(a*z, m+1)
                J = F(a*g*m, v*(m+1)+m)
                n = (a+J)/(m+1)
                assert B.denominator == J.denominator == n.denominator == 1
                assert v*J == m*(B-n)
                assert p*root(k*q/(q+4)) == a*(p+1)-n
        strict = [n for n in range(1, power) if min(row[n] for row in W.values()) < 1]
        counts[power, len(strict)] += 1
    print("unit records by (power, strict columns)", counts)
    b, k, q = [1, 1, 3, 14, 78], F(845, 272), 81
    W, H, s = array(b, k, q, 5)
    assert s[4] == 1 and H[4] == 3
    print("nonunit comparison row 4", [str(W[4][i]) for i in range(4)])

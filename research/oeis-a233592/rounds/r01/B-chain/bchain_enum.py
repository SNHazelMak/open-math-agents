# Enumerate solutions of condition (i) for words b_1<=...<=b_L<q via the closed form
#   q = 2 b^2 / (b (t_r+t_s) + 2 t_r t_s),  b = b_L,
#   t_r = G_{b_{L-1}}...G_{b_2}(1), t_s = G_{b_{L-1}}...G_{b_1}(1), G_b(t) = b/(b+t).
# For each prefix the admissible b are found by the divisor condition (U1 b + V1) | 2 W V1^2.
# Then compute e_i in Z[alpha] (e_{L+2}=1, e_{L+1}=alpha, e_i=b_i(e_{i+1}+e_{i+2})),
# X = |N e_1|/|N e_2|, P = prod b_i, c with q(q+4)=c^2 u, and test (ii) <=> |N e_2| <= gcd(2|N e_1|, cP).
# Cross-check (i) directly in Q(S) as in scripts/chain.py.
# usage: py -X utf8 enum.py L BMAX   (prefix entries b_1..b_{L-1} <= BMAX)
from fractions import Fraction as F
from math import gcd, isqrt
import sys, sympy

def G(b, t): return F(b) / (b + t)

def sqpart(n):
    c = 1
    for p, e in sympy.factorint(n).items():
        c *= p ** (e // 2)
    return c

def eseq(word, q):
    L = len(word)
    e = [None] * (L + 3)
    e[L + 2] = (0, 1)      # (A,B) = A*alpha + B
    e[L + 1] = (1, 0)
    for i in range(L, 0, -1):
        b = word[i - 1]
        e[i] = (b * (e[i + 1][0] + e[i + 2][0]), b * (e[i + 1][1] + e[i + 2][1]))
    return e

def N(v, q):
    A, B = v
    return B * B + q * A * B - q * A * A

def check_i_direct(word, q):
    D = q * q + 4 * q
    def mul(u, v): return (u[0] * v[0] + u[1] * v[1] * D, u[0] * v[1] + u[1] * v[0])
    def inv(u):
        n = u[0] * u[0] - u[1] * u[1] * D; return (u[0] / n, -u[1] / n)
    r = (F(q, 2), F(1, 2))
    for b in reversed(word):
        ir = inv(r); r = (b * (1 + ir[0]), b * ir[1])
    x, y = r
    return (2 * x + 1) ** 2 - 4 * y * y * D == 1, x

def analyse(word, q):
    e = eseq(word, q)
    Nn, Nd = abs(N(e[1], q)), abs(N(e[2], q))
    X = F(Nn, Nd)
    P = 1
    for b in word: P *= b
    c = sqpart(q * (q + 4))
    w = F(c * P, 2 * Nn)
    ok_ii = Nd <= gcd(2 * Nn, c * P)
    return dict(X=X, Nn=Nn, Nd=Nd, P=P, c=c, w=w, denw=w.denominator, ii=ok_ii)

def solutions(L, BMAX, verify=False):
    out = []
    def rec(prefix):
        if len(prefix) == L - 1:
            if L == 1:
                return
            tr = F(1)
            for b in prefix[1:]: pass
            # t_r: apply G_{b_2},...,G_{b_{L-1}} to 1 ; t_s: apply G_{b_1},...,G_{b_{L-1}} to 1
            tr = F(1)
            for b in prefix[1:]: tr = G(b, tr)
            ts = F(1)
            for b in prefix: ts = G(b, ts)
            u = tr + ts; v2 = 2 * tr * ts
            W = sympy.ilcm(u.denominator, v2.denominator)
            U1 = int(u * W); V1 = int(v2 * W)
            T = 2 * W * V1 * V1
            for Gd in sympy.divisors(T):
                if Gd <= V1 or (Gd - V1) % U1: continue
                b = (Gd - V1) // U1
                if b < prefix[-1]: continue
                num = 2 * W * b * b
                if num % Gd: continue
                q = num // Gd
                if q <= b: continue
                word = prefix + [b]
                if verify:
                    ok, x = check_i_direct(word, q)
                    assert ok, (word, q)
                out.append((word, q))
            return
        lo = prefix[-1] if prefix else 1
        for b in range(lo, BMAX + 1):
            rec(prefix + [b])
    rec([])
    return out

if __name__ == '__main__':
    L = int(sys.argv[1]); BMAX = int(sys.argv[2])
    sols = solutions(L, BMAX, verify=True)
    nii = 0
    for word, q in sorted(sols, key=lambda s: s[1]):
        a = analyse(word, q)
        nii += a['ii']
        print('q', q, 'word', word, 'X', a['X'], 'Nd', a['Nd'], 'c', a['c'], 'w', a['w'], '2X~', float(2 * a['X']), 'II' if a['ii'] else '')
    print('total', len(sols), 'with (ii):', nii)

import sys
sys.path.insert(0, r'..\..\r01\B-chain')
from math import gcd, isqrt
from functools import reduce
from fractions import Fraction as Fr
from clean import lastdigits, chain_check, info
from lib import sqf, sqrtfr, vp, primes, minimal_a

# Corpus of ordered (i)-solutions: word = prefix(b_1..b_{L-1}) + [t], tail q.
L = int(sys.argv[1]); CAP = int(sys.argv[2])
sols = []


def rec(prefix):
    if len(prefix) == L - 1:
        for b, q in lastdigits(prefix):
            sols.append((prefix + [b], q))
        return
    lo = prefix[-1] if prefix else 1
    for x in range(lo, CAP + 1):
        rec(prefix + [x])


rec([])


def leg(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def mm(X, Y):
    return [[X[0][0] * Y[0][0] + X[0][1] * Y[1][0], X[0][0] * Y[0][1] + X[0][1] * Y[1][1]],
            [X[1][0] * Y[0][0] + X[1][1] * Y[1][0], X[1][0] * Y[0][1] + X[1][1] * Y[1][1]]]


out = dict(sols=len(sols), h5checks=0, h5fail=0, jdivP_fail=0, h9fail=0, h10fail=0, h10nfail=0, X1=0)
ex = []
for w, q in sols:
    ok, X = chain_check(w, q)
    assert ok
    n, d = X.numerator, X.denominator
    a0 = minimal_a(n)
    # H9: some b0 <= b_1 with integral k  <=> minimal_a(n) <= b_1
    if a0 <= w[0]:
        out['h9fail'] += 1
        ex.append(('H9', w, q, X))
    # H10
    Pn = max(primes(n)) if n > 1 else 1
    Pd = max(primes(d)) if d > 1 else 1
    if X == 1:
        out['X1'] += 1
    if max(Pn, Pd) <= 2 * X:
        out['h10fail'] += 1
        ex.append(('H10', w, q, X))
    if Pn <= 2 * X:
        out['h10nfail'] += 1
        if len([e for e in ex if e[0] == 'H10n']) < 5:
            ex.append(('H10n', w, q, X, 'P+(n)', Pn, 'P+(d)', Pd))
    # H5 inert balance, with b0 = a0 (integral k) and also b0 = 1
    for b0 in (a0, 1):
        k = b0 * b0 * (1 + 1 / X)
        T = q * (q + 4)
        u = sqf(T)
        s = sqrtfr(k / T)
        cf = isqrt(T // u)
        jj = s * cf
        j, c = s.numerator, s.denominator
        word = [b0] + w
        Mx = [[1, 0], [0, 1]]
        P = 1
        for b in word:
            Mx = mm(Mx, [[b, b], [1, 0]])
            P *= b
        cont = reduce(gcd, [Mx[0][0], Mx[0][1], Mx[1][0], Mx[1][1]])
        if P % j:
            out['jdivP_fail'] += 1
            ex.append(('jdivP', w, q, b0, j, P))
        for p in primes(P) | primes(cont):
            if p == 2 or (j * c * cf * jj.numerator * jj.denominator) % p == 0:
                continue
            l = leg(u, p)
            diff = vp(P, p) - 2 * vp(cont, p)
            if l == -1 or l == 0:
                out['h5checks'] += 1
                if (l == -1 and diff != 0) or (l == 0 and not (0 <= diff <= 1)):
                    out['h5fail'] += 1
                    ex.append(('H5', w, q, b0, p, l, diff))
print(out)
for e in ex[:30]:
    print(e)

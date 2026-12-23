"""E11: verify the exact valuation formula of Theorem K (C3) on generated unit-branch words with n = L (mod 2):
for every odd prime p | q+4:  v_p(lambda/c) = ceil(v_p(q+4)/2) + v_p(ga*de) - v_p(P').
Corpus: gen_unit.solutions for L = 5 (prefix <= 40), L = 7 (prefix <= 10), L = 6 (prefix <= 14), L = 8 (prefix <= 8),
plus distinguished (n = 1) odd-L words generated as in e4_thmK.py (L = 5, prefix <= 25).
"""
import sympy
from fractions import Fraction as F
from gen_unit import solutions
from e6_thmG import UV
from e2_stats import T_of
from blib import sqsplit, lam, cond_i


def v(x, p):
    x = F(x)
    if x == 0: return 10**9
    n, d, e = x.numerator, x.denominator, 0
    while n % p == 0: n //= p; e += 1
    while d % p == 0: d //= p; e -= 1
    return e


def check(w, q, n):
    L = len(w); eps = 1 if L % 2 == 0 else -1
    al, be, ga, de = T_of(list(w[:-1]))
    P = 1
    for x in w[:-1]: P *= x
    tau, B, U, V = UV(n, q)
    lm = F(de*(tau - 2*eps), be*B)
    assert lm == lam(w, q)
    c, u = sqsplit(q*(q+4))
    cnt = 0
    for p, e in sympy.factorint(q+4).items():
        if p == 2: continue
        assert v(lm/c, p) == (e+1)//2 + v(ga*de, p) - v(P, p), (w, q, n, p)
        cnt += 1
    return cnt


tot = primes = 0
for L, BM in ((5, 40), (7, 10), (6, 14), (8, 8)):
    def rec(pre):
        global tot, primes
        if len(pre) == L-2:
            for n, w, q in solutions(pre, 10):
                if (n - L) % 2 == 0:
                    primes += check(w, q, n); tot += 1
            return
        lo = pre[-1] if pre else 1
        for x in range(lo, BM+1): rec(pre+[x])
    rec([])
L = 5
def rec1(pre):
    global tot, primes
    if len(pre) == L-1:
        al, be, ga, de = T_of(pre)
        P = 1
        for x in pre: P *= x
        if (2*al*de) % P or (2*be*de) % P: return
        q = 2*al*de//P; t = 2*be*de//P
        if not (pre[-1] <= t < q): return
        w = tuple(pre)+(t,)
        primes += check(w, q, 1); tot += 1
        return
    lo = pre[-1] if pre else 1
    for x in range(lo, 26): rec1(pre+[x])
rec1([])
print('Theorem K exact valuation verified on', tot, 'words,', primes, '(word, odd prime of q+4) pairs')

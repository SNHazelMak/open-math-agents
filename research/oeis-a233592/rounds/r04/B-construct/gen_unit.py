"""Exhaustive generator of ALL unit-branch (n >= 2) solutions of (i) whose first L-2 digits lie in a box.
Given the prefix p = (b_1..b_{L-2}), T_{L-1} = J M_{b_1}...M_{b_{L-2}} = [[al',be'],[ga',de']], P'' = prod p,
E' = be' ga' + al' de'.  With r = b_{L-1}, the branch eta = (1+omega)^n is
    r = (P'' M_n(q) - E')/(2 al' ga'),   t = b_L = (P'' M_n(q) - E')/(P'' B_n(q)),
and the ordering t < q  <=>  P'' A_n(q) < E',  r <= t  <=>  P'' B_n(q) <= 2 al' ga'.
n = 2: t integral  <=>  (q+2) | N2 := (E'+P'')/P''  (divisor enumeration).  n >= 3: q < (E'/P'')^(1/(n-1)).
For each solution compute n0 = num(lambda/c) and the Theorem-K and Theorem-G forced divisors.
usage: py -X utf8 gen_unit.py L B [NMAX] [verify]
"""
import sys, time
from fractions import Fraction as F
from math import gcd
import sympy
from blib import sqsplit, cond_i, lam
from e2_stats import T_of
from e6_thmG import UV, coprime_part


def AB(n, q):
    A, B = 1, 0
    for _ in range(n):
        A, B = A + q*B, A + (q+1)*B
    return A, B


def solutions(prefix, NMAX=8):
    al1, be1, ga1, de1 = T_of(list(prefix))
    P2 = 1
    for x in prefix: P2 *= x
    E1 = be1*ga1 + al1*de1
    out = []
    # n = 2
    if (E1 + P2) % P2 == 0:
        N2 = (E1 + P2)//P2
        for d in sympy.divisors(N2):
            q = d - 2
            if q < 1: continue
            out.append((2, q))
    for n in range(3, NMAX+1):
        q = 1
        while True:
            A, B = AB(n, q)
            if P2*A >= E1: break
            out.append((n, q))
            q += 1
    res = []
    for n, q in out:
        A, B = AB(n, q)
        if P2*A >= E1 or P2*B > 2*al1*ga1: continue
        M = A + q*B
        num = P2*M - E1
        if num <= 0 or num % (2*al1*ga1) or num % (P2*B): continue
        r = num//(2*al1*ga1); t = num//(P2*B)
        if r < prefix[-1] or not (r <= t < q): continue
        res.append((n, tuple(prefix) + (r, t), q))
    return res


def n0_of(w, q, n):
    L = len(w); eps = 1 if L % 2 == 0 else -1
    al, be, ga, de = T_of(list(w[:-1]))
    tau, B, U, V = UV(n, q)
    lm = F(de*(tau - 2*eps), be*B)
    c, u = sqsplit(q*(q+4))
    n0 = (lm/c).numerator
    P = 1
    for x in w[:-1]: P *= x
    K = 1
    if (n - L) % 2 == 0:
        for p, e in sympy.factorint(q+4).items():
            if p > 2 and P % p:
                K *= p**((e+1)//2)
    if eps == 1 and n % 2 == 1:
        G = coprime_part(de, P*U)
    elif eps == -1 and n % 2 == 0:
        G = coprime_part(de, P*V*q)
    else:
        G = 1
    assert n0 % K == 0 and n0 % G == 0
    return n0, K, G, lm, c, u


if __name__ == '__main__':
    L = int(sys.argv[1]); BM = int(sys.argv[2])
    NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    verify = len(sys.argv) > 4
    t0 = time.time()
    cnt = {}; surv = []; hits = []; best = None
    def rec(pre):
        global best
        if len(pre) == L-2:
            for n, w, q in solutions(pre, NMAX):
                if verify: assert cond_i(w, q), (w, q)
                n0, K, G, lm, c, u = n0_of(w, q, n)
                key = (n, 'L even' if L % 2 == 0 else 'L odd')
                s = cnt.setdefault(key, [0, 0])
                s[0] += 1
                if max(K, G) > w[0]: s[1] += 1
                else: surv.append((F(n0, w[0]), w, q, n, n0, K, G))
                if n0 <= w[0]: hits.append((w, q, n, n0))
                r = F(n0, w[0])
                if best is None or r < best[0]: best = (r, w, q, n, n0)
            return
        lo = pre[-1] if pre else 1
        for x in range(lo, BM+1): rec(pre + [x])
    rec([])
    print('L=%d prefix(b_1..b_{L-2})<=%d NMAX=%d  time %.1fs' % (L, BM, NMAX, time.time()-t0))
    for key in sorted(cnt): print('  n=%d %s: %d solutions, killed by K or G: %d' % (key[0], key[1], *cnt[key]))
    print('  (ii)-hits:', hits)
    print('  min n0/b1 overall:', best)
    surv.sort()
    print('  survivors of K/G: %d; smallest n0/b1:' % len(surv))
    for s in surv[:15]: print('   ', s)

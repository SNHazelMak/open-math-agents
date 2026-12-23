import sys
from fractions import Fraction as F
from math import gcd, isqrt
import sympy

def T_of(prefix):
    al, be, ga, de = 1, 1, 1, 0
    for x in prefix:
        al, be, ga, de = al*x + be, al*x, ga*x + de, ga*x
    return al, be, ga, de

def x1_of(word, q):
    D = q*q + 4*q
    def inv(u):
        n = u[0]*u[0] - u[1]*u[1]*D; return (u[0]/n, -u[1]/n)
    r = (F(q, 2), F(1, 2))
    for b in reversed(word):
        ir = inv(r); r = (b*(1 + ir[0]), b*ir[1])
    return r  # x_1 = r0 + r1 S

def ceilsqrt_div(n):
    a = 1
    for p, e in sympy.factorint(n).items(): a *= p**((e+1)//2)
    return a

def dist_words(L, BMAX):
    def rec(prefix):
        if len(prefix) == L-1:
            al, be, ga, de = T_of(prefix)
            P = 1
            for x in prefix: P *= x
            if (2*be*de) % P: return
            t = 2*be*de//P
            if t < prefix[-1]: return
            num = 2*be*ga if L % 2 == 0 else 2*al*de
            if num % P: return
            q = num//P
            if q <= t: return
            yield (prefix+[t], q)
            return
        lo = prefix[-1] if prefix else 1
        for x in range(lo, BMAX+1):
            yield from rec(prefix+[x])
    yield from rec([])

if __name__ == '__main__':
    L = int(sys.argv[1]); B = int(sys.argv[2])
    rows = []
    for w, q in dist_words(L, B):
        X, Y = x1_of(w, q)
        # closed form check
        al, be, ga, de = T_of(w[:-1]); P = 1
        for x in w[:-1]: P *= x
        if L % 2 == 0: rho = F(be*(be*ga+2*P), ga*de*de)
        else: rho = F(al*be*be, de*(al*de+2*P))
        assert X == 1/(rho-1), (w, q)
        Dl, nu = X.numerator, X.denominator
        mu = ceilsqrt_div(Dl)
        rows.append((F(mu, w[0]), w, q, nu, Dl, mu))
    rows.sort()
    print('count', len(rows), 'min mu/b1', rows[0][0] if rows else None)
    nus = sorted(set(r[3] for r in rows))
    print('min nu', nus[:10])
    for r in rows[:int(sys.argv[3]) if len(sys.argv) > 3 else 15]:
        print(float(r[0]), r[1], 'q', r[2], 'nu', r[3], sympy.factorint(r[3]), 'Delta', sympy.factorint(r[4]), 'mu', r[5])

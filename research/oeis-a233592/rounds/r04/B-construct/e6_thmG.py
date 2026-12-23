"""E6: exact check of the unit-branch norm identities (Theorem G) on the round-1 n>=2 corpus and on generated
distinguished words, and the 'forced divisor of a' each corollary yields.
For each word, with a := n0 (least admissible a) and k := a^2 q(q+4)/lambda^2 (rational in general), check
  (I)  a^2 P'^2 = N(Y) (a^2 al^2 - k ga^2),  N(Y) = de^2 (eps tau_n - 2)/(q B_n^2)
  (II) k P'^2   = N(X) (k ga^2 - a^2 al^2),  N(X) = -be^2 (eps tau_n + 2)/(q B_n^2)
and report the a-divisor forced by: K (q+4 primes), G-de (part of de coprime to P'*U or P'*V*q), G-be.
"""
import ast, glob, os
from fractions import Fraction as F
from math import gcd
import sympy
from blib import sqsplit, lam
from e2_stats import T_of


def AB(n, q):
    A, B = 1, 0
    for _ in range(n):
        A, B = A + q*B, A + (q+1)*B
    return A, B


def UV(n, q):
    A, B = AB(n, q)
    tau = 2*A + q*B
    if n % 2:
        U2, V2 = (tau+2)//(q+4), (tau-2)//q
    else:
        U2, V2 = tau+2, (tau-2)//(q*(q+4))
    U, V = sympy.integer_nthroot(U2, 2)[0], sympy.integer_nthroot(V2, 2)[0]
    assert U*U == U2 and V*V == V2 and U*V == B
    return tau, B, U, V


def coprime_part(x, y):
    """largest divisor of x coprime to y"""
    g = gcd(x, y)
    while g > 1:
        x //= g
        g = gcd(x, y)
    return x


def analyse(w, q, n):
    L = len(w); eps = 1 if L % 2 == 0 else -1
    al, be, ga, de = T_of(list(w[:-1]))
    P = 1
    for x in w[:-1]: P *= x
    tau, B, U, V = UV(n, q)
    lm = lam(w, q)
    assert lm == F(de*(tau - 2*eps), be*B)
    c, u = sqsplit(q*(q+4))
    n0 = (lm/c).numerator
    a = n0
    k = F(a*a*q*(q+4))/(lm*lm)
    NY = F(de*de*(eps*tau - 2), q*B*B)
    NX = F(-be*be*(eps*tau + 2), q*B*B)
    assert a*a*P*P == NY*(a*a*al*al - k*ga*ga)
    assert k*P*P == NX*(k*ga*ga - a*a*al*al)
    # forced divisors of a
    K = 1
    if (n - L) % 2 == 0:
        for p, e in sympy.factorint(q+4).items():
            if p > 2 and P % p:
                K *= p**((e+1)//2)
    if eps == 1 and n % 2 == 1:        # (A): de | a P' U
        Gde = coprime_part(de, P*U)
    elif eps == -1 and n % 2 == 0:     # (B): de^2 | q a^2 P'^2 V^2
        Gde = coprime_part(de, P*V*q)
    else:
        Gde = 1
    assert n0 % K == 0 and n0 % Gde == 0
    return n0, K, Gde


if __name__ == '__main__':
    SRC = os.path.join('..', '..', 'r01', 'B-chain')
    stats = {}
    for fn in sorted(glob.glob(os.path.join(SRC, 'bs_L*.txt'))):
        for line in open(fn):
            if not line.startswith('('): continue
            w, q, n, a0 = ast.literal_eval(line.strip())
            n0, K, Gde = analyse(tuple(w), q, n)
            assert n0 == a0
            key = ('L even' if len(w) % 2 == 0 else 'L odd', 'n=%d' % n)
            s = stats.setdefault(key, [0, 0, 0, 0])
            s[0] += 1
            s[1] += K > w[0]
            s[2] += Gde > w[0]
            s[3] += max(K, Gde) > w[0]
            if max(K, Gde) <= w[0]:
                print('  survivor', w, q, 'n', n, 'n0', n0, 'K', K, 'Gde', Gde)
    for key, s in sorted(stats.items()):
        print(key, 'total %d, killed by K %d, by G-de %d, by either %d' % tuple(s))

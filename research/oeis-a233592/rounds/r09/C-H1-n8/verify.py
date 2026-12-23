"""Exact checks for report claims C1 (normal form) and C2 (local criterion).

C1: for random nondecreasing 7-digit prefixes and random s, compare the Lean
quantities t=G/delta, q=Ht/(E+delta), k=A(At+2B)/(C(Ct+2D)) (as rationals)
with the normal-form expressions, z=pi'/C' rational, e=D'/h rational.
C2: compare local_ok with a brute-force search over s mod p^N on random data.
Usage: py -X utf8 verify.py
"""
import random
from fractions import Fraction as Fr
from math import gcd
from local import local_ok, brute_local, v

def matrix(word):
    A, B, C, D = 1, 0, 0, 1
    for b in word:
        A, B, C, D = A*b+B, A*b, C*b+D, C*b
    return A, B, C, D

random.seed(1)
cnt = 0
for _ in range(3000):
    a = random.randint(1, 30)
    w = [a]
    for i in range(6):
        w.append(w[-1]+random.randint(0, 40))
    s = w[-1]+random.randint(0, 50)
    A1, B1, C1, D1 = matrix(w)
    A, B, C, D = matrix(w+[s])
    pi = 1
    for b in w:
        pi *= b
    assert B1*C1-A1*D1 == pi          # even length: det M' = -pi'
    delta = A*D-B*C
    assert delta == pi*s
    G = 2*B*D; E = A*D+B*C; H = 2*A*C
    t = Fr(G, delta); q = H*t/(E+delta)
    k = Fr(A)*(A*t+2*B)/(C*(C*t+2*D))
    z = Fr(pi, C1)
    g = gcd(A1, C1); N = A1//g; h = C1//g
    e = Fr(D1, h)
    assert B1 == N*e+z
    sig = g*s+e
    assert t == 2*g*N*s/z
    assert q == 2*N*sig/z
    assert k == N*(N*sig+2*z)/(sig*h*h)
    assert k-Fr(N*N, h*h) == 2*z*Fr(N, h)/C
    cnt += 1
print('C1 identities checked on', cnt, 'random words')

# C2: local criterion vs brute force
random.seed(2)
bad = 0; tested = 0
for _ in range(4000):
    p = random.choice([2, 3, 5, 7])
    def rv():
        return p**random.randint(0, 3)*random.choice([1, 2, 3, 5, 7, 11, 13, 17])
    N = rv(); h = rv()
    if gcd(N, h) != 1:
        continue
    g = rv(); z = rv(); e = random.randint(1, 300)
    Nmax = v(2*z, p)+2*v(h, p)+v(g, p)+v(N, p)+v(z, p)+3
    if p**Nmax > 200000:
        continue
    tested += 1
    a = local_ok(p, N, h, g, e, z)
    b = brute_local(p, N, h, g, e, z, Nmax)
    if a != b:
        bad += 1
        print('MISMATCH', p, N, h, g, e, z, a, b)
print('C2 local criterion vs brute force:', tested, 'cases,', bad, 'mismatches')

# continuant identities used in C1 converse and Remarks R1-R2
def Pc(ws):
    n = len(ws); tot = 0
    for mask in range(1 << n):
        if mask & (mask >> 1):
            continue
        pr = 1
        for i in range(n):
            if not (mask >> i) & 1:
                pr *= ws[i]
        tot += pr
    return tot
random.seed(5)
for _ in range(500):
    w = sorted(random.randint(1, 50) for _ in range(7))
    A, B, C, D = matrix(w)
    assert A == w[0]*Pc(w[1:]) and C == w[1]*Pc(w[2:]) and D == w[1]*w[6]*Pc(w[2:6])
    assert Pc(w[1:]) == w[1]*Pc(w[2:])+w[2]*Pc(w[3:])
    assert 2*D > C > D
print('continuant identities (A\'=aP(B..), C\'=BP_5, D\'=B d5 P_4, 1/2<D\'/C\'<1) ok on 500 words')

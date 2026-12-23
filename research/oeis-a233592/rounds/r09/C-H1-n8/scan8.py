"""Independent exact forward scan for the distinguished even length L=8.

For every a in [A0,A1] and every non-good gap 1<=g<=2a (g does not divide 2a^2),
k=a^2+g, compute the Blazys digits b_0..b_6 of sqrt k exactly and test whether
    z = a*b_2*...*b_6 / P(b_2,...,b_6)
is an integer (P = path continuant).  This integrality is necessary for the
distinguished branch at L=8 (NB13/report C1).  If it is, the full completion
test of report C1 is run.

Early exit (proved in report C6): with R_i = P(b_2..b_{i+1})/prod, if
    (a-1) * R_i * (b+1)^r < a * b^r,
where b is the last digit computed and r the number of inner digits still to
come, then a/R_5 > a-1, so z is not an integer (z<a always).
Usage: py -X utf8 scan8.py A0 A1
"""
from math import gcd, isqrt
from fractions import Fraction as Fr
from sys import argv

def digits(k, a, need):
    X, Y, Z = 0, 1, 1  # sqrt k
    out = []
    for _ in range(need):
        b = (X+isqrt(k*Y*Y))//Z
        out.append(b)
        u = X-b*Z
        X, Y, Z = -b*Z*u, b*Z*Y, k*Y*Y-u*u
        c = gcd(gcd(X, Y), Z)
        X, Y, Z = X//c, Y//c, Z//c
    return out

def matrix(word):
    A, B, C, D = 1, 0, 0, 1
    for b in word:
        A, B, C, D = A*b+B, A*b, C*b+D, C*b
    return A, B, C, D

def completion(word):
    """C1 test: return list of (s,t,q,k) completions for the 7-digit prefix."""
    A7, B7, C7, D7 = matrix(word)
    pi = 1
    for b in word:
        pi *= b
    if pi % C7:
        return []
    z = pi//C7
    g = gcd(A7, C7); N = A7//g; h = C7//g
    assert D7 % h == 0 and B7 == N*(D7//h)+z
    e = D7//h
    R0 = (-N*N) % (h*h)
    if R0 == 0 or (2*z*N) % R0:
        return []
    sig = 2*z*N//R0
    if (sig-e) % g:
        return []
    s = (sig-e)//g
    if s < word[-1] or (2*g*N*s) % z or (4*N*N) % R0:
        return []
    k = (N*N+R0)//(h*h)
    return [(s, 2*g*N*s//z, 4*N*N//R0, k)]

def scan(A0, A1):
    tot = full = zint = 0
    hits = []
    for a in range(A0, A1+1):
        for gap in range(1, 2*a+1):
            if (2*a*a) % gap == 0:
                continue
            k = a*a+gap
            tot += 1
            X, Y, Z = 0, 1, 1
            word = []
            Pm, P0, Pi = 1, 1, 1   # P_{i-2}, P_{i-1} style continuant data
            dprev = 1
            dead = False
            for i in range(7):
                b = (X+isqrt(k*Y*Y))//Z
                word.append(b)
                u = X-b*Z
                X, Y, Z = -b*Z*u, b*Z*Y, k*Y*Y-u*u
                c = gcd(gcd(X, Y), Z)
                X, Y, Z = X//c, Y//c, Z//c
                if i >= 2:
                    # P_j = d_j P_{j-1} + d_{j-1} P_{j-2}, with d_0 P_{-1} := 1
                    Pm, P0 = P0, b*P0+dprev*Pm
                    dprev = b
                    Pi *= b
                if i >= 1:
                    r = 6-i
                    if r > 0 and (a-1)*P0*(b+1)**r < a*Pi*b**r:
                        dead = True
                        break
            if dead:
                continue
            full += 1
            if (a*Pi) % P0 == 0:
                zint += 1
                comp = completion(word)
                hits.append((k, tuple(word), comp))
    print('A', A0, A1, 'radicands', tot, 'full7', full, 'z-integral', zint, 'hits', hits[:20])

if __name__ == '__main__':
    scan(int(argv[1]), int(argv[2]))

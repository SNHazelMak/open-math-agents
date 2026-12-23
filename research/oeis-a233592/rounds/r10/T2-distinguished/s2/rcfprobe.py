# Exploratory: how often is a reduced Blazys convergent A_i/C_i an RCF convergent of sqrt k?
from math import gcd, isqrt
import sys
def blazys(k, M):
    X, Y, Z = 0, 1, 1
    out = []
    for _ in range(M):
        b = (X + isqrt(k*Y*Y)) // Z
        out.append(b)
        v = X - b*Z
        X, Y, Z = -b*Z*v, b*Z*Y, k*Y*Y - v*v
        c = gcd(gcd(X, Y), Z); X//=c; Y//=c; Z//=c
    return out
def rcf_convs(k, M):
    a0 = isqrt(k); P, Q = 0, 1; p0, q0, p1, q1 = 1, 0, a0, 1
    res = {(a0, 1)}
    P, Q, aa = a0, k - a0*a0, a0
    for _ in range(M):
        aa = (a0 + P)//Q
        p0, q0, p1, q1 = p1, q1, aa*p1+p0, aa*q1+q0
        res.add((p1, q1))
        P = aa*Q - P; Q = (k - P*P)//Q
    return res
cnt = {}; tot = 0
A1 = int(sys.argv[1])
for a in range(2, A1+1):
    for g in range(1, 2*a+1):
        if (2*a*a) % g == 0: continue
        k = a*a+g; tot += 1
        w = blazys(k, 9)
        A, B, C, D = 1, 0, 0, 1
        conv = rcf_convs(k, 400)
        for i, b in enumerate(w):
            A, B, C, D = A*b+B, A*b, C*b+D, C*b
            gg = gcd(A, C); N, h = A//gg, C//gg
            if (N, h) in conv:
                cnt[i+1] = cnt.get(i+1, 0) + 1
print('radicands', tot, 'index->count of reduced Blazys convergents that are RCF convergents', sorted(cnt.items()))

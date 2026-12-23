# Test: for words (b_0..b_{N-1}; q) with trace(M(alpha))=0, check P*e1^2 == 2 j c e^2
# where M = prod [[b,b],[1,0]], e = content(M), x0 = (j/c) S, e1 = gcd(c, gcd(2,q)).
from fractions import Fraction as F
from math import gcd, isqrt
import sys

def matmul(X, Y):
    return [[X[0][0]*Y[0][0]+X[0][1]*Y[1][0], X[0][0]*Y[0][1]+X[0][1]*Y[1][1]],
            [X[1][0]*Y[0][0]+X[1][1]*Y[1][0], X[1][0]*Y[0][1]+X[1][1]*Y[1][1]]]

def word_matrix(w):
    M = [[1, 0], [0, 1]]
    for b in w:
        M = matmul(M, [[b, b], [1, 0]])
    return M

QMAX = int(sys.argv[1]); LMAX = int(sys.argv[2])
cnt = 0; bad = 0; kint = 0
stats = []
for q in range(3, QMAX):
    Dq = q*q + 4*q
    def rec(w, lo):
        global cnt, bad, kint
        if len(w) >= 2:
            M = word_matrix(w)
            A, B = M[0]; C, D = M[1]
            E = A*D + B*C; G = 2*B*D; H = 2*A*C
            if q*(H - E) == G:
                # x0 = (A al + B)/(C al + D), al=(q+S)/2 ; compute coefficient of S
                # numerator: A q/2 + B + (A/2) S ; denominator: C q/2 + D + (C/2) S
                n0, n1 = F(A*q, 2) + B, F(A, 2)
                d0, d1 = F(C*q, 2) + D, F(C, 2)
                N = d0*d0 - d1*d1*Dq
                X = (n0*d0 - n1*d1*Dq)/N
                Y = (n1*d0 - n0*d1)/N
                assert X == 0
                s = Y; j, c = s.numerator, s.denominator
                P = 1
                for b in w: P *= b
                e = gcd(gcd(A, B), gcd(C, D))
                e1 = gcd(c, gcd(2, q))
                ok = P*e1*e1 == 2*j*c*e*e
                cnt += 1
                if not ok:
                    bad += 1
                    if bad < 10: print('FAIL', q, w, P, e, j, c)
                k = s*s*Dq
                if k.denominator == 1:
                    kint += 1
                    print('k integer', q, w, k, 'floor', isqrt(int(k)), 'c', c, 'e', e)
                stats.append((q, tuple(w), e, j, c))
        if len(w) == LMAX:
            return
        for b in range(lo, q):
            rec(w + [b], b)
    rec([], 1)
print('trace-zero words', cnt, 'identity failures', bad, 'k integer', kint)
for t in stats[:25]: print(t)

"""Core exact library for B-construct (round r04).

Conventions: inner word w = (b_1,...,b_L), tail digit q.
W' = M_{b_1} ... M_{b_L}, M_b = [[b,b],[1,0]].
Y = W' M_q W'^{-1}.  (i) <=> Y11 - Y22 = 2*Y12.  lambda := 2*Y12.
(ii) <=> numerator of lambda/c (lowest terms) <= b_1, where q(q+4) = c^2 u, u squarefree.
"""
from fractions import Fraction as F
from math import gcd, isqrt
from functools import lru_cache
import sympy


def matmul(A, B):
    return [[A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]],
            [A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]]]


def wordmat(word):
    W = [[1, 0], [0, 1]]
    for b in word:
        W = matmul(W, [[b, b], [1, 0]])
    return W


@lru_cache(maxsize=None)
def sqsplit(n):
    """n = c^2 u with u squarefree; return (c, u)."""
    c, u = 1, 1
    for p, e in sympy.factorint(n).items():
        c *= p**(e//2)
        if e % 2:
            u *= p
    return c, u


def Ymat(word, q):
    W = wordmat(word)
    (w11, w12), (w21, w22) = W
    d = w11*w22 - w12*w21
    WM = [[q*w11+w12, q*w11], [q*w21+w22, q*w21]]
    adj = [[w22, -w12], [-w21, w11]]
    P = matmul(WM, adj)
    return [[F(P[i][j], d) for j in range(2)] for i in range(2)], W, d


def cond_i(word, q):
    Y, W, d = Ymat(word, q)
    return Y[0][0]-Y[1][1] == 2*Y[0][1]


def lam(word, q):
    Y, W, d = Ymat(word, q)
    return 2*Y[0][1]


def a0(word, q):
    """Least admissible a (numerator of lambda/c); (ii) iff a0 <= b_1."""
    c, u = sqsplit(q*(q+4))
    r = lam(word, q)/c
    return r.numerator, r.denominator, c, u


# ---------- forward Blazys orbit (exact) ----------
def floor_root(A, B, C):
    """floor of the positive root of A x^2 = B x + C, A,C>0."""
    # root >= m  <=>  sqrt(D) >= 2Am - B  <=>  isqrt(D) >= 2Am - B  (integers)
    return (B + isqrt(B*B + 4*A*C))//(2*A)


def forward(k, steps=40, stop_digit=None):
    """Digits of sqrt k.  State: x is the positive root of A x^2 = B x + C.
    Returns (digits, first_fixed_index or None)."""
    A, B, C = 1, 0, k
    digs = []
    for i in range(steps):
        b = floor_root(A, B, C)
        digs.append(b)
        # fixed point x^2 = b x + b ?
        g = gcd(gcd(A, B), C)
        if (A//g, B//g, C//g) == (1, b, b):
            return digs, i
        if stop_digit is not None and b > stop_digit:
            return digs, None
        # x = b(1+1/z):  A b^2 (z+1)^2 = B b (z+1) z + C z^2
        nA = B*b + C - A*b*b
        nB = b*(2*A*b - B)
        nC = A*b*b
        g = gcd(gcd(nA, nB), nC)
        A, B, C = nA//g, nB//g, nC//g
    return digs, None


def k_from(word, q, a):
    """Given (i) and integer a, the radicand k = a^2 q(q+4)/lambda^2 (rational)."""
    L = lam(word, q)
    return F(a*a*q*(q+4)) / (L*L)

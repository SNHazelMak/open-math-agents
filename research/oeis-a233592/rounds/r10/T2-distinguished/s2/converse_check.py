"""Constructive check of the converse direction of session-1 Lemma 4 (odd L) and of r09 C1 (even L).

Search small positive prefixes w_0..w_{L-2} (any order, digits <= DMAX) and radicands k = u H^2
(u squarefree, H <= HMAX).  Whenever the forced data are integral
   odd  L: R = N^2 - k h^2 > 0, z = H pi'/A' in Z, s = 2uHzh/(gR) - B'/A' in Z_{>0}, t = 2Hghs/z, q = 4kh^2/R in Z
   even L: R = k h^2 - N^2 > 0, z = pi'/C' in Z, s = (2zN/R - e)/g in Z_{>0},     t = 2gNs/z, q = 4N^2/R in Z
we append s and evaluate the Lean hypothesis list of R1.H1.R1 with Lean's integer division
(t := G / delta, q := (H t)/(E + delta), floor division, all quantities positive) and check:
   delta | G, E+delta | H t, Lean t = formula t, Lean q = formula q, radicand equation, s <= t, t < q is a premise of the converse and is not tested.
(The ordering of the digits and the range a^2 < k <= a^2+2a are not imposed: they are premises of the
converse, not consequences of the algebra being checked.)
Usage: py -X utf8 -B converse_check.py L DMAX HMAX
"""
import sys
from itertools import product
from math import gcd, isqrt


def mat(word):
    A, B, C, D = 1, 0, 0, 1
    for b in word:
        A, B, C, D = A * b + B, A * b, C * b + D, C * b
    return A, B, C, D


def sqfree(n):
    return all(n % (p * p) for p in range(2, isqrt(n) + 1))


def lean_check(word, k, t_f, q_f):
    A, B, C, D = mat(word)
    E = A * D + B * C
    G = 2 * B * D
    Hh = 2 * A * C
    delta = abs(A * D - B * C)
    t = G // delta
    q = (Hh * t) // (E + delta)
    ok = (G % delta == 0 and (Hh * t) % (E + delta) == 0 and t == t_f and q == q_f
          and k * C * (C * t + 2 * D) == A * (A * t + 2 * B) and word[-1] <= t)
    return ok


def main(L, dmax, hmax):
    us = [u for u in range(2, 60) if sqfree(u)]
    found = bad = 0
    examples = []
    for pre in product(range(1, dmax + 1), repeat=L - 1):
        if pre[0] < 2:
            continue
        A1, B1, C1, D1 = mat(pre)
        pi = 1
        for x in pre:
            pi *= x
        g = gcd(A1, C1)
        N, h = A1 // g, C1 // g
        for u in us:
            for H in range(1, hmax + 1):
                k = u * H * H
                if L % 2:
                    R = N * N - k * h * h
                    if R <= 0 or (H * pi) % A1:
                        continue
                    z = H * pi // A1
                    num = 2 * u * H * z * h * A1 - B1 * g * R
                    den = g * R * A1
                    if num <= 0 or num % den:
                        continue
                    s = num // den
                    if (2 * H * g * h * s) % z or (4 * k * h * h) % R:
                        continue
                    t_f, q_f = 2 * H * g * h * s // z, 4 * k * h * h // R
                else:
                    R = k * h * h - N * N
                    if R <= 0 or pi % C1 or D1 % h:
                        continue
                    z = pi // C1
                    e = D1 // h
                    if (2 * z * N) % R:
                        continue
                    sig = 2 * z * N // R
                    if sig - e <= 0 or (sig - e) % g:
                        continue
                    s = (sig - e) // g
                    if (2 * g * N * s) % z or (4 * N * N) % R:
                        continue
                    t_f, q_f = 2 * g * N * s // z, 4 * N * N // R
                found += 1
                if lean_check(pre + (s,), k, t_f, q_f):
                    if len(examples) < 5:
                        examples.append((pre + (s,), k, t_f, q_f))
                else:
                    bad += 1
                    print('MISMATCH', pre, s, k)
    print('L', L, 'instances with all forced data integral', found, 'Lean-check failures', bad)
    for x in examples:
        print('example word', x[0], 'k', x[1], 't', x[2], 'q', x[3])


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))

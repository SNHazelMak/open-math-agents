"""Exact checks of the Pell-side forms (s2 report, P1-P3) on all (q, j) with q <= QMAX, 1 <= j < c.

q(q+4) = c^2 u (u squarefree), k = j^2 u (non-square since u > 1).
even type: N/h = jq/c reduced, G = gcd(jq, c), R = k h^2 - N^2
odd  type: N/h = j(q+4)/c reduced, G = gcd(j(q+4), c), R = N^2 - k h^2
Checks:
  P1  R | 4 gcd(k, N^2) and gcd(k, N^2) | u gcd(N, j)^2
  P2  even: R = 4 j^2 q / G^2, q = 4N^2/R, q+4 = 4kh^2/R, h^2 | q+4 ;  odd: R = 4 j^2 (q+4)/G^2, q+4 = 4N^2/R, q = 4kh^2/R, h^2 | q
  P3  Legendre: if 2hR < h sqrt(k) + N then N/h is an RCF convergent of sqrt k (and conversely we count
      how often the regime holds, and how often N/h is a convergent outside the regime)
Usage: py -X utf8 -B pellforms.py QMAX
"""
import sys
from math import gcd, isqrt


def sqpart(n):
    # n = r^2 * s, s squarefree; return (r, s)
    r, s, p = 1, 1, 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        r *= p ** (e // 2)
        if e % 2:
            s *= p
        p += 1
    return r, s * n


def rcf_convergents(k, hmax):
    a0 = isqrt(k)
    res = {(a0, 1)}
    p0, q0, p1, q1 = 1, 0, a0, 1
    P, Q = a0, k - a0 * a0
    while q1 <= hmax:
        aa = (a0 + P) // Q
        p0, q0, p1, q1 = p1, q1, aa * p1 + p0, aa * q1 + q0
        res.add((p1, q1))
        P = aa * Q - P
        Q = (k - P * P) // Q
    return res


def main(qmax):
    stats = dict(cases=0, P1=0, P2=0, regime=0, regime_conv=0, conv_outside=0)
    for q in range(1, qmax + 1):
        c, u = sqpart(q * (q + 4))
        if u == 1:
            continue
        for j in range(1, c):
            k = j * j * u
            for par in ('even', 'odd'):
                num = j * q if par == 'even' else j * (q + 4)
                G = gcd(num, c)
                N, h = num // G, c // G
                R = k * h * h - N * N if par == 'even' else N * N - k * h * h
                stats['cases'] += 1
                assert R > 0
                ok1 = (4 * gcd(k, N * N)) % R == 0 and (u * gcd(N, j) ** 2) % gcd(k, N * N) == 0
                if par == 'even':
                    ok2 = (R * G * G == 4 * j * j * q and 4 * N * N == q * R and 4 * k * h * h == (q + 4) * R
                           and (q + 4) % (h * h) == 0)
                else:
                    ok2 = (R * G * G == 4 * j * j * (q + 4) and 4 * N * N == (q + 4) * R and 4 * k * h * h == q * R
                           and q % (h * h) == 0)
                stats['P1'] += ok1
                stats['P2'] += ok2
                x = 2 * h * R - N
                regime = x < 0 or x * x < h * h * k
                conv = (N, h) in rcf_convergents(k, h)
                if regime:
                    stats['regime'] += 1
                    stats['regime_conv'] += conv
                elif conv:
                    stats['conv_outside'] += 1
    print(stats)
    assert stats['P1'] == stats['P2'] == stats['cases'] and stats['regime'] == stats['regime_conv']
    print('all P1/P2 identities and the Legendre implication hold')


if __name__ == '__main__':
    main(int(sys.argv[1]))

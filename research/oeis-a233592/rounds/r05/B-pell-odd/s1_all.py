# Test the defect-integrality condition (S1) alone on all orbits: is z = j*P_{L-1}/A_{L-1} ever an integer (< j)?
# k = j^2 u with u squarefree. usage: py -X utf8 s1_all.py KMAX LMAX
from math import isqrt, gcd
import sys
from scan_odd import orbit

def sqfree_split(k):
    # k = j^2 u with u squarefree
    j = 1; u = 1; m = k; p = 2
    while p * p <= m:
        e = 0
        while m % p == 0:
            m //= p; e += 1
        j *= p ** (e // 2)
        if e % 2: u *= p
        p += 1
    u *= m
    return j, u

KMAX = int(sys.argv[1]); LMAX = int(sys.argv[2])
hits = {}
for k in range(2, KMAX + 1):
    a = isqrt(k)
    if a * a == k:
        continue
    j, u = sqfree_split(k)
    ob = orbit(k, LMAX)
    b = [o[0] for o in ob]
    A, B = 1, 0
    P = 1
    for i in range(LMAX - 1):
        A, B = A * b[i] + B, A * b[i]
        P *= b[i]
        n = i + 1  # A = A_n, P = P_n ; condition at n = L-1
        L = n + 1
        if L >= 3 and (j * P) % A == 0:
            g = k - a * a
            good = (2 * a * a) % g == 0
            hits.setdefault((L, good), []).append((k, j, u, b[:L + 1]))
for key in sorted(hits):
    v = hits[key]
    print('L', key[0], 'good', key[1], 'count', len(v), 'examples', v[:6])

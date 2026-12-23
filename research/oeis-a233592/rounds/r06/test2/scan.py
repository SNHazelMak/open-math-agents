# Exact scan of U_i = A/gcd(A,B^2), V_i = den Tr(x_{i+1}) on Blazys orbits of sqrt k (nongood k).
import sys
from math import gcd, isqrt
from collections import Counter, defaultdict

def orbit(k, imax):
    A, B, C = 1, 0, k
    out = []
    for i in range(imax):
        Dl = B * B + 4 * A * C
        b = (B + isqrt(Dl)) // (2 * A)
        D = C + B * b - A * b * b
        M = 2 * A * b - B
        U = A // gcd(A, B * B)
        V = D // gcd(D, b * M)
        out.append((i, A, B, C, b, D, M, U, V))
        nA, nB, nC = D, b * M, A * b * b
        g = gcd(gcd(nA, nB), nC)
        A, B, C = nA // g, nB // g, nC // g
    return out

if __name__ == '__main__':
    KMAX = int(sys.argv[1]); IMAX = int(sys.argv[2])
    small = defaultdict(list)
    pairs = Counter()
    for k in range(2, KMAX + 1):
        a = isqrt(k)
        if a * a == k: continue
        g0 = k - a * a
        if (2 * a * a) % g0 == 0: continue
        for (i, A, B, C, b, D, M, U, V) in orbit(k, IMAX):
            if i == 0: continue
            if U * V <= 6:
                pairs[(i, U, V)] += 1
                if len(small[(i, U, V)]) < 6: small[(i, U, V)].append(k)
    for key in sorted(pairs):
        print(key, pairs[key], small[key])

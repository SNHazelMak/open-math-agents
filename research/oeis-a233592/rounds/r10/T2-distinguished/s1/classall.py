"""Divisor-class test on ALL Egyptian n=8 prefixes (not only local survivors).

For every Egyptian inner word (egypt8.egypt) and every B in [a,d1]:
  class  : exists sigma | 2zN with sigma == e (mod g)                      (any size)
  big    : ... and sigma >= g*d5+e
  tq     : ... and z | 2gN s, z | 2N sigma  (t,q integral), s=(sigma-e)/g
  h2     : ... and h^2 | N sigma + 2z  (k integral)
Usage: py -X utf8 classall.py AMAX
"""
import sys
from math import gcd
from collections import Counter
from pathlib import Path
from sympy import divisors

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'r09' / 'C-H1-n8'))
import egypt8  # noqa: E402
from egypt8 import egypt, matrix  # noqa: E402


def main(amax):
    C = Counter()
    ex = []
    for a in range(2, amax + 1):
        for (_, z, I) in egypt(a):
            for B in range(a, I[0] + 1):
                A7, B7, C7, D7 = matrix((a, B) + I)
                g = gcd(A7, C7)
                N, h = A7 // g, C7 // g
                e = D7 // h
                T = 2 * z * N
                ds = [s for s in divisors(T) if (s - e) % g == 0]
                C['prefix'] += 1
                if not ds:
                    continue
                C['class'] += 1
                ds = [s for s in ds if s >= g * I[-1] + e]
                if not ds:
                    continue
                C['big'] += 1
                ds2 = [s for s in ds if (2 * g * N * ((s - e) // g)) % z == 0 and (2 * N * s) % z == 0]
                if not ds2:
                    continue
                C['tq'] += 1
                if len(ex) < 15:
                    ex.append((a, z, B, I, g, e, ds2[:3], [((N * s + 2 * z) % (h * h)) for s in ds2[:3]]))
                ds3 = [s for s in ds2 if (N * s + 2 * z) % (h * h) == 0]
                if ds3:
                    C['h2'] += 1
        print(a, dict(C), flush=True)
    for x in ex:
        print(x)


if __name__ == '__main__':
    main(int(sys.argv[1]))

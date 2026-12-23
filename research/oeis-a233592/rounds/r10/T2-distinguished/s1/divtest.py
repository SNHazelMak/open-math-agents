"""Study the referee's global divisor test on the archived n=8 local survivors.

For each survivor prefix (a,B,I) recompute (N,h,g,e,z) from the matrix, factor T=2zN and list all
divisors sigma of T with sigma == e (mod g) (any size).  Report how many exist and the largest one
relative to M = g*d5+e.
"""
import json, sys
from math import gcd
from pathlib import Path
from sympy import factorint, divisors

SRC = Path(__file__).resolve().parents[3] / 'r09' / 'C-H1-n8'


def mat(word):
    A, B, C, D = 1, 0, 0, 1
    for b in word:
        A, B, C, D = A * b + B, A * b, C * b + D, C * b
    return A, B, C, D


def pdata(word):
    A, B, C, D = mat(word)
    pi = 1
    for b in word:
        pi *= b
    assert pi % C == 0
    z = pi // C
    g = gcd(A, C)
    N, h = A // g, C // g
    assert D % h == 0
    e = D // h
    assert B == N * e + z
    return N, h, g, e, z


def main():
    out = []
    for fn in ('local_surv.json', 'local_surv_f2.json'):
        recs = json.loads((SRC / fn).read_text())
        for r in recs:
            w = (r['a'], r['B'], *r['I'])
            N, h, g, e, z = pdata(w)
            T = 2 * z * N
            M = g * w[-1] + e
            divs = [s for s in divisors(T) if (s - e) % g == 0]
            big = max(divs) if divs else 0
            out.append((fn, w, g, e, z, len(divs), big, M, T))
    nz = sum(1 for o in out if o[5] > 0)
    print('records', len(out), 'with some divisor in class', nz)
    ratios = sorted((o[6] / o[7], o) for o in out if o[5] > 0)
    for rr, o in ratios[-10:]:
        print(round(rr, 4), o[1], 'g', o[2], 'e', o[3], 'z', o[4], 'ndiv', o[5])
    # distribution of gcd(e,g)
    from collections import Counter
    print(Counter(gcd(o[2], o[3]) for o in out).most_common(10))
    print(Counter((o[2] - o[3]) for o in out).most_common(15))


if __name__ == '__main__':
    main()

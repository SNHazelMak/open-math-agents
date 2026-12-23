"""How much of X,U,Y,V is forced by the prime-to-2P support lemma?
Usage: python support_stats.py L cap
For each solution: s = prime-to-2P part of XUYV (determined by (q+4)t^2/q alone),
B = b1^2 (b1+1)^2. Counts solutions where s >= B (support lemma alone excludes it).
"""
import sys
from math import gcd, prod
from multiprocessing import Pool
from fold import tails


def strip(n, M):
    g = gcd(n, M)
    while g > 1:
        n //= g
        g = gcd(n, M)
    return n


def work(args):
    L, cap, b1 = args
    out = []

    def rec(prefix):
        if len(prefix) == L - 1:
            P = prod(prefix)
            for t, r in tails(prefix):
                X, U, Y, V = r['X'], r['U'], r['Y'], r['V']
                s = strip(X * U * Y * V, 2 * P)
                Bd = b1 * b1 * (b1 + 1) ** 2
                sXU = strip(X * U, 2 * P)
                out.append((tuple(prefix), t, r['q'], X, U, Y, V, s >= Bd, s, Bd, X * U // sXU))
            return
        for x in range(prefix[-1], cap + 1):
            rec(prefix + [x])

    rec([b1])
    return out


if __name__ == '__main__':
    L, cap = int(sys.argv[1]), int(sys.argv[2])
    with Pool(8) as pool:
        res = pool.map(work, [(L, cap, b) for b in range(2, cap + 1)], chunksize=1)
    allr = [x for o in res for x in o]
    n = len(allr)
    forced = sum(1 for x in allr if x[7])
    print(f'L={L} cap={cap} (b1>=2) solutions={n} support-alone-excludes={forced}')
    rest = [x for x in allr if not x[7]]
    # among the rest, how small is the 2P-part of XU relative to b1^2?
    rest.sort(key=lambda x: x[10] / x[0][0] ** 2)
    for x in rest[:15]:
        print('rest', x[:7], 's=', x[8], 'B=', x[9], 'P-part(XU)=', x[10])

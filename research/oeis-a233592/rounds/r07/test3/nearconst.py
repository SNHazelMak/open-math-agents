"""Near-constant prefixes: b_1 = m, b_i in [m, m+D] nondecreasing, all t.
Usage: python nearconst.py L mmin mmax D
"""
import sys
from multiprocessing import Pool
from fold import tails, radicand_test


def work(args):
    L, m, D = args
    n = L - 1
    out = []
    cnt = 0

    def rec(prefix):
        nonlocal cnt
        if len(prefix) == n:
            for t, r in tails(prefix):
                cnt += 1
                X, U = r['X'], r['U']
                a0, ok = radicand_test(r)
                out.append((max(X, U) / m ** 2, tuple(prefix), t, r['q'], X, U, r['Y'], r['V'], a0, ok))
            return
        for x in range(prefix[-1], m + D + 1):
            rec(prefix + [x])

    rec([m])
    return cnt, out


if __name__ == '__main__':
    L, m0, m1, D = map(int, sys.argv[1:5])
    with Pool(8) as pool:
        res = pool.map(work, [(L, m, D) for m in range(m0, m1 + 1)], chunksize=1)
    tot = sum(c for c, _ in res)
    allr = sorted(x for _, o in res for x in o)
    print(f'L={L} m={m0}..{m1} D={D} solutions={tot} strong-viol={sum(1 for x in allr if x[0] <= 1)} radicand={sum(1 for x in allr if x[-1])}')
    for x in allr[:12]:
        print(round(x[0], 4), x[1:])

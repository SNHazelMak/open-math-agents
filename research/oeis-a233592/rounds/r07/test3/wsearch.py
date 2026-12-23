"""Window search: only t in the J-window t < gcd(t,2) P b1(b1+1)/I (Lemma C5).
Finds every height-sieve survivor and every integer radicand (late tail) for the given prefixes.
Usage: python wsearch.py L cap [b1min] [b1max]
"""
import sys
from fractions import Fraction as Fr
from multiprocessing import Pool
from fold import tails_window, radicand_test


def work(args):
    L, cap, b1 = args
    out = []
    cnt = 0

    def rec(prefix):
        nonlocal cnt
        if len(prefix) == L - 1:
            for t, r in tails_window(prefix):
                cnt += 1
                q, I, J = r['q'], r['I'], r['J']
                rho = Fr(I * I * (q + 4) * t * t, J * J * q)
                Bd = b1 * b1 * (b1 + 1) ** 2
                hs = rho.numerator * rho.denominator / Bd
                a0, ok = radicand_test(r)
                strong = max(r['X'], r['U']) <= b1 * b1
                out.append((hs, tuple(prefix), t, q, r['X'], r['U'], r['Y'], r['V'], strong, a0, ok))
            return
        for x in range(prefix[-1], cap + 1):
            rec(prefix + [x])

    rec([b1])
    return cnt, out


if __name__ == '__main__':
    L, cap = int(sys.argv[1]), int(sys.argv[2])
    b1min = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    b1max = int(sys.argv[4]) if len(sys.argv) > 4 else cap
    with Pool(14) as pool:
        res = pool.map(work, [(L, cap, b) for b in range(b1max, b1min - 1, -1)], chunksize=1)
    tot = sum(c for c, _ in res)
    allr = sorted((x for _, o in res for x in o), key=lambda x: x[0])
    print(f'L={L} cap={cap} b1 in [{b1min},{b1max}] window-solutions={tot} '
          f'HS-survivors={sum(1 for x in allr if x[0] < 1)} H4-strong-viol={sum(1 for x in allr if x[8])} '
          f'radicand={sum(1 for x in allr if x[10])}')
    for x in allr[:8]:
        print(round(x[0], 4), x[1:])

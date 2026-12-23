"""Height sieve: rho = (I/J)^2 (q+4) t^2 / q = UV/XY.  A late tail needs H(rho) < b1^2 (b1+1)^2,
where H = numerator*denominator in lowest terms (since H(rho) <= XUYV <= a^2 k).
Usage: python height_sieve.py L cap [b1min]
"""
import sys
from math import gcd, prod
from fractions import Fraction as Fr
from multiprocessing import Pool
from fold import tails, radicand_test


def work(args):
    L, cap, b1 = args
    out = []
    cnt = 0

    def rec(prefix):
        nonlocal cnt
        if len(prefix) == L - 1:
            for t, r in tails(prefix):
                cnt += 1
                q, I, J = r['q'], r['I'], r['J']
                rho = Fr(I * I * (q + 4) * t * t, J * J * q)
                Hh = rho.numerator * rho.denominator
                Bd = b1 * b1 * (b1 + 1) ** 2
                XUYV = r['X'] * r['U'] * r['Y'] * r['V']
                assert rho == Fr(r['U'] * r['V'], r['X'] * r['Y'])
                out.append((Hh / Bd, tuple(prefix), t, q, rho, r['X'], r['U'], r['Y'], r['V'], XUYV / Bd))
            return
        for x in range(prefix[-1], cap + 1):
            rec(prefix + [x])

    rec([b1])
    return cnt, out


if __name__ == '__main__':
    L, cap = int(sys.argv[1]), int(sys.argv[2])
    b1min = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    with Pool(12) as pool:
        res = pool.map(work, [(L, cap, b) for b in range(b1min, cap + 1)], chunksize=1)
    tot = sum(c for c, _ in res)
    allr = sorted((x for _, o in res for x in o), key=lambda x: x[0])
    surv = [x for x in allr if x[0] < 1]
    print(f'L={L} cap={cap} b1>={b1min} solutions={tot} height-sieve survivors={len(surv)}')
    for x in allr[:10]:
        print(round(x[0], 4), x[1:4], 'rho', x[4], 'XUYV/B', round(x[9], 3))

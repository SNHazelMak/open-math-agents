"""Exhaustive search over ordered prefixes b_1<=...<=b_n<=cap, all t by divisor enumeration.
Usage: python search.py L cap [b1min]
Checks identities and the H4 conjecture; prints violations.
"""
import sys
from math import gcd, prod
from multiprocessing import Pool
from fold import tails, radicand_test, fac


def strip(n, P2):
    """remove from n all primes dividing P2"""
    g = gcd(n, P2)
    while g > 1:
        n //= g
        g = gcd(n, P2)
    return n


def check(prefix, t, r):
    q, A, C, F, G = r['q'], r['A'], r['C'], r['F'], r['G']
    I, J, R, T, X, Y, U, V = (r[k] for k in 'IJRTXYUV')
    P = prod(prefix)
    assert q * F * G == (q + 4) * t * t * A * C
    assert abs(A * G - C * F) == 2 * P
    assert q * J * J * U * V == (q + 4) * t * t * I * I * X * Y
    assert (2 * P) % (I * J) == 0
    m = 2 * P // (I * J)
    assert abs(R * R * X * V - T * T * Y * U) == m
    assert gcd(R, m) == 1 and gcd(T, m) == 1
    assert gcd(X * U, Y * V) == 1
    # support lemma
    num, den = (q + 4) * t * t, q
    g = gcd(num, den)
    num //= g
    den //= g
    assert strip(U * V, 2 * P) == strip(num, 2 * P), (prefix, t)
    assert strip(X * Y, 2 * P) == strip(den, 2 * P), (prefix, t)


def work(args):
    L, cap, b1 = args
    n = L - 1
    res = []
    cnt = 0

    def rec(prefix):
        nonlocal cnt
        if len(prefix) == n:
            for t, r in tails(prefix):
                cnt += 1
                check(prefix, t, r)
                X, U, Y, V = r['X'], r['U'], r['Y'], r['V']
                b1sq = prefix[0] ** 2
                strong = max(X, U) <= b1sq
                weak = X * U <= b1sq
                a0, ok = radicand_test(r)
                ratio = (max(X, U), b1sq)
                res.append((tuple(prefix), t, r['q'], X, U, Y, V, strong, weak, a0, ok))
            return
        lo = prefix[-1]
        for x in range(lo, cap + 1):
            rec(prefix + [x])

    rec([b1])
    return cnt, res


if __name__ == '__main__':
    L = int(sys.argv[1])
    cap = int(sys.argv[2])
    with Pool(8) as pool:
        out = pool.map(work, [(L, cap, b1) for b1 in range(1, cap + 1)], chunksize=1)
    total = sum(c for c, _ in out)
    allres = [x for _, r in out for x in r]
    strong = [x for x in allres if x[7]]
    weak = [x for x in allres if x[8]]
    real = [x for x in allres if x[10]]
    print(f'L={L} cap={cap} solutions={total} strong-viol={len(strong)} weak(XU<=b1^2)={len(weak)} radicand={len(real)}')
    for x in strong[:15]:
        print('STRONG', x)
    for x in real[:15]:
        print('REAL', x)
    # closest cases
    best = sorted(allres, key=lambda x: max(x[3], x[4]) / x[0][0] ** 2)[:8]
    for x in best:
        print('closest', x[:7], 'ratio', round(max(x[3], x[4]) / x[0][0] ** 2, 4))

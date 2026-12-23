"""Full enumeration (all t by Mapika divisors) testing:
  H4s : max(X,U) > b1^2                       (H4 first lemma as stated)
  H4w : max(X,U) > (b1-1)^2 or max(Y,V) >= b1^2 (sharpened four-way, sufficient by C3)
  HS  : H(rho) >= (b1-1)^2 b1^2               (height sieve conjecture, sufficient by C5)
  REAL: integer radicand exists (C3 criterion)
Usage: python search2.py L cap
"""
import sys
from fractions import Fraction as Fr
from multiprocessing import Pool
from fold import tails, radicand_test


def work(args):
    L, cap, b1 = args
    cnt = 0
    viol = {'H4s': [], 'H4w': [], 'HS': [], 'REAL': []}
    best = {'H4s': None, 'HS': None}

    def rec(prefix):
        nonlocal cnt
        if len(prefix) == L - 1:
            for t, r in tails(prefix):
                cnt += 1
                X, U, Y, V, q, I, J = (r[k] for k in ('X', 'U', 'Y', 'V', 'q', 'I', 'J'))
                rec_ = (tuple(prefix), t, q, X, U, Y, V)
                s = Fr(max(X, U), b1 * b1)
                if best['H4s'] is None or s < best['H4s'][0]:
                    best['H4s'] = (s, rec_)
                if s <= 1:
                    viol['H4s'].append(rec_)
                if not (max(X, U) > (b1 - 1) ** 2 or max(Y, V) >= b1 * b1):
                    viol['H4w'].append(rec_)
                rho = Fr(I * I * (q + 4) * t * t, J * J * q)
                h = Fr(rho.numerator * rho.denominator, ((b1 - 1) * b1) ** 2 if b1 > 1 else 1)
                if best['HS'] is None or h < best['HS'][0]:
                    best['HS'] = (h, rec_)
                if h < 1:
                    viol['HS'].append(rec_)
                if radicand_test(r)[1]:
                    viol['REAL'].append(rec_)
            return
        for x in range(prefix[-1], cap + 1):
            rec(prefix + [x])

    rec([b1])
    return cnt, viol, best


if __name__ == '__main__':
    L, cap = int(sys.argv[1]), int(sys.argv[2])
    with Pool(14) as pool:
        res = pool.map(work, [(L, cap, b) for b in range(cap, 1, -1)], chunksize=1)
    tot = sum(c for c, _, _ in res)
    out = f'L={L} cap={cap} (2<=b1) solutions={tot}'
    for key in ('H4s', 'H4w', 'HS', 'REAL'):
        v = [x for _, vi, _ in res for x in vi[key]]
        out += f' {key}-viol={len(v)}'
    print(out)
    for key in ('H4s', 'H4w', 'HS', 'REAL'):
        for x in [x for _, vi, _ in res for x in vi[key]][:5]:
            print(key, x)
    for key in ('H4s', 'HS'):
        bs = sorted((b[key] for _, _, b in res if b[key] is not None), key=lambda z: z[0])[:3]
        for s, x in bs:
            print('closest', key, round(float(s), 4), x)

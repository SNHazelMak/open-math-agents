"""How often does each necessary condition alone exclude a rational terminal word?
  C7  : every prime of b1 is coprime to CG  -> excluded
  C5.3: t >= gcd(t,2) (b1-1) b1 P / I       -> excluded (ceiling)
  C5.1: H(rho) >= (b1-1)^2 b1^2              -> excluded (height sieve)
  C5.4: prime-to-2P part of num*den of (q+4)t^2/q >= (b1-1)^2 b1^2 -> excluded (smoothness)
Usage: python sieve_stats.py L cap
"""
import sys
from math import gcd, prod
from fractions import Fraction as Fr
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
    c = [0, 0, 0, 0, 0, 0]

    def rec(prefix):
        if len(prefix) == L - 1:
            P = prod(prefix)
            Bd = ((b1 - 1) * b1) ** 2
            for t, r in tails(prefix):
                q, I, J, C, G = r['q'], r['I'], r['J'], r['C'], r['G']
                c[0] += 1
                e7 = strip(b1, C * G) == b1
                e53 = t * I >= gcd(t, 2) * (b1 - 1) * b1 * P
                rho = Fr(I * I * (q + 4) * t * t, J * J * q)
                e51 = rho.numerator * rho.denominator >= Bd
                Q = Fr((q + 4) * t * t, q)
                e54 = strip(Q.numerator, 2 * P) * strip(Q.denominator, 2 * P) >= Bd
                c[1] += e7
                c[2] += e53
                c[3] += e51
                c[4] += e54
                c[5] += (e7 or e53 or e51 or e54)
            return
        for x in range(prefix[-1], cap + 1):
            rec(prefix + [x])

    rec([b1])
    return c


if __name__ == '__main__':
    L, cap = int(sys.argv[1]), int(sys.argv[2])
    with Pool(6) as pool:
        res = pool.map(work, [(L, cap, b) for b in range(cap, 1, -1)], chunksize=1)
    tot = [sum(x[i] for x in res) for i in range(6)]
    print(f'L={L} cap={cap} words={tot[0]} C7-excl={tot[1]} ceiling-excl={tot[2]} '
          f'height-excl={tot[3]} smooth-excl={tot[4]} any-excl={tot[5]}')

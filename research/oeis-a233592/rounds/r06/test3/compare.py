"""Enumerate C5's nonunit comparison fractions and the length-four sieve."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from sys import argv

from flint import fmpz


def divisors(n, power=1):
    divs = [1]
    for p, exp in fmpz(n).factor():
        divs = [d*int(p)**e for d in divs for e in range(power*exp+1)]
    return divs


def candidates(h, minimum=0):
    for w in range(1, h):
        if gcd(w, h) > 1:
            continue
        for d in divisors(h*h-w*w, 2):
            v, rem = divmod(d+h*h, w)
            if rem:
                continue
            q, rem = divmod((v-w)**2, d)
            if rem or q <= minimum:
                continue
            yield q, v, w


def check(h, q, n, l, stats):
    # n/h = T0, l/h = T1. Here s, m, r, t are the four inner digits.
    assert gcd(n, h) == 1 and (n-l)**2 == q*(n*l-h*h)
    top = min(isqrt(n//(4*h)), (q-2)//2)
    if top < h:
        return
    stats['comparison'] += 1
    if top//h <= 32:
        choices = range(h, top+1, h)
    else:
        choices = (M-1 for M in divisors(n+h) if h < M <= top+1 and (M-1) % h == 0)
    for m in choices:
        if (n+h) % (m+1):
            continue
        stats['m'] += 1
        if m <= 100:
            firsts = range(1, m+1)
        else:
            firsts = ((U+1)//(m+1)-1 for U in divisors((m//h)*(n-h))
                      if 2*m < U <= m*(m+2) and (U+1) % (m+1) == 0)
        for s in firsts:
            U = s*(m+1)+m
            z = n-h*(2*U+1)
            r, rem = divmod(m*z, 2*h*U*(m+1))
            if rem or not (m <= r and 2*r < q-1):
                continue
            stats['r'] += 1
            ratio = Fraction(U*U*(n+l+2*h),s*s*(m+1)**2*(n+l-2*h))
            if len(argv) > 2 and (stats['r'] <= 20 or ratio.denominator <= s*s):
                print('prefix', h, s, m, r, Fraction(q*z, n-l), q, ratio)
            if ratio.denominator <= s*s:
                stats['small-den'] += 1
            t, rem = divmod(q*z, n-l)
            if rem or not r <= t < q:
                continue
            stats['hit'] += 1
            print('word', h, s, m, r, t, q, n, l, flush=True)


if __name__ == '__main__':
    stats = Counter()
    for h in range(2, int(argv[1])+1):
        for q, n, l in candidates(h, 2*h+1):
            stats['candidates'] += 1
            for shift in range(3):
                check(h, q, n, l, stats)
                n, l = (q+2)*n-l, n
        if h % 50 == 0:
            print(h, stats, flush=True)
    print(stats)

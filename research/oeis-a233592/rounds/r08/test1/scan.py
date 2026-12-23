"""Exact ray tests. python -B scan.py qmax; python -B scan.py units jmax powers"""
from fractions import Fraction
from math import gcd, isqrt
import sys


def expand(p, h, bound=None):
    m = E = 1
    digits = []
    while h:
        b, r = divmod(p, h)
        e = gcd(b, r)
        ell = b // e
        m *= ell
        if bound is not None and m > bound:
            return None
        E *= e
        digits.append(b)
        p, h = ell*h, r//e
    assert p == 1
    return digits, m, E


def rays(n):
    # Odd-prime square roots of square parts, with the 2-part corrected below.
    root = [1]*(n+5)
    for d in range(2, isqrt(n+4)+1):
        if root[d] > 1:
            continue
        for x in range(d*d, n+5, d*d):
            root[x] = d * root[x//(d*d)]
    for q in range(1, n+1):
        c = root[q]*root[q+4]
        if (q//root[q]**2) % 2 == (q+4)//root[q+4]**2 % 2 == 0:
            c *= 2
        if c >= 5:
            yield q, c, q*(q+4)//(c*c)


def units(powers):
    for u, T, Y in [(2, 6, 4), (3, 4, 2), (5, 3, 1), (6, 10, 4),
                    (7, 16, 6), (10, 38, 12), (11, 20, 6), (13, 11, 3),
                    (15, 8, 2), (17, 66, 16), (19, 340, 78), (21, 5, 1)]:
        X, c = 2, 0
        for _ in range(powers):
            X, c = (T*X+u*Y*c)//2, (Y*X+T*c)//2
            assert X*X-u*c*c == 4
            yield X-2, c, u


def crossing(p, h, E, digits, z):
    m = 1
    for b in digits:
        e = gcd(b, p)
        if z % gcd(m, E):
            return True
        p, h = b//e*h, (p-b*h)//e
        m *= b//e
        E //= e
    return False


def scan(seq, jmax=None, bound=None):
    eligible = 0
    counts, viol, best = [0, 0], [0, 0], [None, None]
    clean = [0, 0]
    for q, c, u in seq:
        for j in range(1, c if jmax is None else min(c, jmax+1)):
            if j*q % c == 0:
                continue
            k = j*j*u
            a = isqrt(k)
            if 2*a*a % (k-a*a) == 0:
                continue
            eligible += 1
            for parity, num in ((1, j*q), (0, j*(q+4))):
                g = gcd(num, c)
                p, h = num//g, c//g
                if h < 5 or p//h != a:
                    continue
                den = 2*(a+1)*h
                output = expand(p, h, None if bound is None else den*bound)
                if output is None:
                    continue
                digits, m, E = output
                if len(digits) < 5 or len(digits) % 2 != parity:
                    continue
                if E % h if parity else (j*E) % p:
                    continue
                counts[parity] += 1
                record = Fraction(m, den), q, j, u, digits, p, h, m, E
                z = E//h if parity else j*E//p
                if not crossing(p, h, E, digits, z):
                    clean[parity] += 1
                    if clean[parity] <= 3:
                        print("no crossing", record, flush=True)
                if best[parity] is None or record < best[parity]:
                    best[parity] = record
                if m <= den:
                    viol[parity] += 1
                    if viol[parity] <= 3:
                        print("violation", record, flush=True)
    print("eligible", eligible, "bound", bound, "upper/lower", counts, viol, best, "clean", clean)


if __name__ == '__main__':
    if sys.argv[1] == 'units':
        scan(units(int(sys.argv[3])), int(sys.argv[2]), 10000)
    else:
        scan(rays(int(sys.argv[1])))

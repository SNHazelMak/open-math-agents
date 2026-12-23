"""Independent direct fourth-digit enumeration, not the divisor method."""
from collections import Counter
from math import gcd, isqrt, prod
import sys


def candidates(H, z, a, local_only):
    # At any partial prefix, each unfilled digit adds at most H/(z*digit)
    # to P/prod on a solution; all unfilled digits are strictly increasing.
    for c in range(a+1, 5*H//(H-z)+1):
        r = H*c - z*(c+1)
        if r <= 0:
            continue
        for d in range(c+1, 4*H*c//r+1):
            p = c*d+c+d
            t = H*c*d - z*p
            if t <= 0:
                continue
            if local_only:
                if z % gcd(c, d):
                    continue
                V = z*d*(c+1)
                emin = max(d+1, V//t+1)
                emax = 3*H*c*d//t
                # The fourth vertex condition gives b | z*p. With s=z*p/b,
                # the equation becomes w*(e*(t-s)-V) = z*p*e+V.
                for s in range(1, min(t, z*p//(emin+1)+1)):
                    b, rem = divmod(z*p, s)
                    if rem:
                        continue
                    lo = max(emin, V//(t-s)+1)
                    hi = min(emax, b-1)
                    if t > 2*s:
                        hi = min(hi, (V*(b+1)-1)//(b*(t-2*s)))
                    for e in range(lo, hi+1):
                        w, rem = divmod(z*p*e+V, e*(t-s)-V)
                        if rem == 0:
                            assert w > b
                            yield c, d, e, b, w
                continue
            for e in range(d+1, 3*H*c*d//t+1):
                m = e*p + d*(c+1)
                U = H*c*d*e - z*m
                if U <= 0:
                    continue
                V = z*e*p
                W = z*m
                # w = W*b/(U*b-V); w > b iff 0 < U*b-V < W.
                for b in range(max(e, V//U)+1, (V+W-1)//U+1):
                    w, rem = divmod(W*b, U*b-V)
                    if rem == 0:
                        yield c, d, e, b, w


def examine(k, H, z, digits):
    c, d, e, b, w = digits
    A, B, C, D = 1, 0, 0, 1
    a = isqrt(k)
    for x in reversed((a, *digits)):
        A, B, C, D = x*(A+C), x*(B+D), A, B
    assert z*A == a*H*prod(digits)
    g = gcd(A, C)
    N, h = A//g, C//g
    R = N*N-k*h*h
    local = all(z % gcd(x, l*r) == 0 for l, x, r in zip((1, c, d, e, b), digits, (d, e, b, w, 1)))
    first, last = c*d+c+d, b*w+b+w
    remote = (e*last+b*(w+1), last, (c+1)*(w+1), first, e*first+d*(c+1))
    local = local and all(z*y % x == 0 for x, y in zip(digits, remote))
    pell = 4*k*h*h % R == 0
    if pell:
        print("divisibility", k, digits, R, h, local)
    return local, R > 0, 0 < R < h*h, pell


def run(bound, local_only):
    stats = Counter()
    for H in range(2, bound+1):
        for u in range(2, 25):
            k = u*H*H
            a = isqrt(k)
            if not u % 4 or not u % 9 or 2*a*a % (k-a*a) == 0:
                continue
            for f in range(1, H):
                if u*f*f >= 25:
                    break
                for digits in candidates(H, H-f, a, local_only):
                    record = examine(k, H, H-f, digits)
                    if not local_only or record[0]:
                        stats[record] += 1
    print(stats, sum(stats.values()))


def outside(bound):
    # R >= h^2 and R | 4k imply h <= 2 sqrt(k); recover the word by rational division.
    for H in range(2, bound+1):
        for u in range(2, 25):
            k = u*H*H
            a = isqrt(k)
            if not u % 4 or not u % 9 or 2*a*a % (k-a*a) == 0:
                continue
            for h in range(1, isqrt(4*k)+1):
                for N in range(isqrt((k+1)*h*h-1)+1, (a+1)*h):
                    R = N*N-k*h*h
                    if gcd(N, h) > 1 or 4*k % R:
                        continue
                    v, d, word = N, h, []
                    while d and len(word) < 7:
                        b, rem = divmod(v, d)
                        word.append(b)
                        v, d = b*d, rem
                    if len(word) != 6 or any(x >= y for x, y in zip(word, word[1:])):
                        continue
                    A, B = 1, 0
                    for x in word:
                        A, B = A*x+B, A*x
                    z, rem = divmod(H*prod(word), A)
                    if not rem and u*(H-z)**2 < 25:
                        print("outside", u, H, z, k, word, N, h, R, examine(k, H, z, word[1:]))


if __name__ == '__main__':
    run(int(sys.argv[1]), False)
    run(24, True)
    outside(24)

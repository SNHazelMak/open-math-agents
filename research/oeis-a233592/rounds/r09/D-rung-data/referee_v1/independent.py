"""Independent, integer/Fraction-only verification of D-rung-data C1–C5."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from math import comb, gcd, isqrt, prod


def matrix(w):
    a, b, c, d = 1, 0, 0, 1
    for x in reversed(w):
        a, b, c, d = x*(a+c), x*(b+d), a, b
    assert a*d-b*c == (-1)**len(w)*prod(w)
    return a, b, c, d


@cache
def divisors(n):
    out = [1]
    p = 2
    while p*p <= n:
        if n % p == 0:
            old = out[:]
            power = 1
            while n % p == 0:
                n //= p
                power *= p
                out.extend(x*power for x in old)
        p += 1 if p == 2 else 2
    if n > 1:
        out += [x*n for x in out]
    return tuple(out)


def terminals(a, b, c, d, lo):
    # Remove the common factor before splitting t by gcd(t,G').
    E, G, H = a*d+b*c, 2*b*d, 2*a*c
    f = gcd(E, G, H)
    e, g, h = E//f, G//f, H//f
    for r in divisors(g):
        v0 = g//r
        # v = e*u+v0 divides h*r. Enumerate its smaller complementary factor
        # j = h*r/v rather than testing the original W divisors.
        u0 = (lo+r-1)//r
        limit = h*r//(e*u0+v0)
        for i in divisors(h):
            if i > limit:
                continue
            # j=i*l has unique i=gcd(h,j) and l|r with gcd(h/i,l)=1.
            for l in divisors(r):
                j = i*l
                if j > limit or gcd(h//i, l) != 1:
                    continue
                u, rem = divmod(h*r//j-v0, e)
                if rem or gcd(u, v0) != 1:
                    continue
                t, q = r*u, j*u*u
                if q > t:
                    assert t >= lo
                    yield t, q


def check(w, mat, t, q):
    a, b, c, d = mat
    E, G, H = a*d+b*c, 2*b*d, 2*a*c
    W = E*t+G
    assert w[-1] <= t < q and q*W == H*t*t and H*G*G % W == 0
    # Constant terms upon reducing numerator/denominator squares by y^2=t*y+t^2/q.
    k = F((a*t)**2+q*b*b, (c*t)**2+q*d*d)
    assert k*c*(c*t+2*d) == a*(a*t+2*b)
    assert w[0]**2 < k < (w[0]+1)**2
    return k


def length_five():
    counts, rows, seen = Counter(), {}, set()
    denominators, gaps, nonsf = Counter(), Counter(), Counter()
    expected = {}
    for suffix, t, q, base in [
        ((1, 2, 6, 9), 30, 32, F(72, 25)),
        ((1, 3, 6, 6), 27, 30, F(85, 27)),
        ((2, 3, 6, 10), 45, 48, F(52, 27)),
        ((2, 8, 8, 12), 80, 85, F(1513, 720)),
        ((7, 9, 9, 10), 132, 143, F(351, 275)),
    ]:
        for m in range(1, suffix[0]+1):
            expected[((m,)+suffix, t, q)] = m*m*base
    for index, w in enumerate(combinations_with_replacement(range(1, 13), 5), 1):
        a, b, c, d = mat = matrix(w)
        for t, q in terminals(*mat, w[-1]):
            key = w, t, q
            assert key not in seen
            seen.add(key)
            k = check(w, mat, t, q)
            sig = prod(w)*t-2*b*d
            counts[sig == 0] += 1
            if sig == 0:
                continue
            assert sig < 0 and k.denominator != 1
            assert gcd(w[2], w[1]*w[3]) == w[2]
            rows[key] = k
            denominators[k.denominator] += 1
            gaps[q-t] += 1
            red = (q+4)//gcd(q, 4)
            if any(red % (x*x) == 0 for x in range(2, isqrt(red)+1)):
                nonsf[q] += 1
    print("5", index, counts, denominators, gaps, nonsf)
    assert index == comb(16, 5) and counts == {True:2364, False:13}
    assert rows == expected
    assert denominators == {25:1, 27:3, 275:6, 720:1, 180:1, 11:1}
    assert gaps == {2:1, 3:3, 5:2, 11:7} and nonsf == {32:1, 143:7}


def distinguished(n, cap):
    count = 0
    odd = n % 2
    hits = [0]*4
    integral = {}
    best = None
    for index, w in enumerate(combinations_with_replacement(range(1, cap+1), n), 1):
        a, b, c, d = mat = matrix(w)
        delta = prod(w)
        t, rt = divmod(2*b*d, delta)
        q, rq = divmod(2*(a*d if odd else b*c), delta)
        if rt or rq or t < w[-1] or q <= t:
            continue
        k = check(w, mat, t, q)
        assert k.denominator != 1
        count += 1
        z = (k*c*c-a*a) if odd else (a*a-k*c*c)
        assert z*(b if odd else d)**2 == (k if odd else 1)*delta**2
        assert 0 < z < w[-3]**2
        item = z/w[-3]**2, w, t, q, k, z
        best = item if best is None or item < best else best
        for j, x in enumerate(w[-4:]):
            hits[j] += (z.numerator % (x*x) == 0)
        if z.denominator == 1:
            assert z.numerator % (w[-3]**2)
            integral[w] = z.numerator
    assert index == comb(n+cap-1, n)
    groups = Counter((w[-4:-1], z) for w, z in integral.items())
    print(n, index, count, hits, best, groups)
    if odd:
        assert count == 13376 and not integral and hits == [10618,10099,10293,6186]
        assert best == (F(879,1477681), (1,1,1,1,12,12,12), 66912, 72078,
                        F(4064496,1477681), F(126576,1477681))
    else:
        assert count == 11205 and hits == [8594,9094,9169,6102]
        assert groups == {((6,7,8),1):12, ((6,7,8),4):6, ((9,9,9),9):8, ((8,9,10),1):2}
        assert best[:4] == (F(1,3364), (1,1,1,1,1,10,10,10), 107880, 117738)
        assert best[-1] == F(25,841)
        assert min(w[-3] for w in integral) == 7
        assert integral[(2,2,3,6,8,9,10,10)] == integral[(2,2,5,5,6,7,8,8)] == 1
        assert integral[(4,4,5,5,6,7,8,8)] == 4
        print("Minima by integral Z:", {z:min(w for w in integral if integral[w] == z)
                                        for z in set(integral.values())})
        expected = {(2,x,3,6,8,9,10,10):1 for x in (2,3)}
        expected.update({(m,x,5,5,6,7,8,s):(m//2)**2
                         for m in (2,4) for x in range(m,6) for s in range(8,11)})
        expected.update({(5,x,8,8,9,9,9,s):9 for x in range(5,9) for s in (9,10)})
        assert integral == expected


def controls():
    for n, t, q, k, z in [(5, 30, 48, F(100,39), F(4,39)),
                           (6, 80, 128, F(66,25), F(1,25))]:
        w = (1,)*n
        a, b, c, d = mat = matrix(w)
        assert prod(w)*t == 2*b*d and check(w,mat,t,q) == k
        assert abs(k*c*c-a*a) == z
        print("Control", w, t, q, k, z)


if __name__ == "__main__":
    length_five()
    distinguished(7,12)
    distinguished(8,10)
    controls()

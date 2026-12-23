"""Independent H4 audit: iterate (r + s sqrt(k))/t, not primitive forms."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt


def states(k, r, s, t, count):
    for _ in range(count):
        z = k*s*s
        b = (r + isqrt(z)) // t
        assert b >= 1 and (b*t-r)**2 < z < ((b+1)*t-r)**2
        h = gcd(t*t, 2*r*t, z-r*r)
        A, B, C = t*t//h, 2*r*t//h, (z-r*r)//h
        u = A // gcd(A, B*B)
        yield b, A, B, C, u
        diff = b*t-r
        r, s, t = b*t*diff, b*t*s, z-diff*diff
        h = gcd(r, s, t)
        r, s, t = r//h, s//h, t//h


def first_step(a, g, state, nxt, cases):
    e = gcd(g, a*a)
    G, n = g//e, a*a//e
    b, A, B, C, u = state
    _, H, J, _, _ = nxt
    v = H//gcd(H, J)
    assert (A, B, C) == (G, 2*n, n)
    assert u == G//gcd(G, 4) and u*v >= 3
    if G not in (4, 8):
        return
    cases[G] += 1
    s = n//4
    if G == 4:
        digit, D, factor = (n-1)//2, 2*n-1, 3
    elif n % 4 == 1:
        digit, D, factor = s, 6*s+1, 5
    else:
        digit, D, factor = s+1, 2*s+1, 3
    assert b == digit and D == C+B*b-A*b*b and v == D//gcd(D, factor)


def real_orbits():
    checks, first, gaps, cases = Counter(), Counter(), Counter(), Counter()
    minima = {}
    for k in range(2, 200001):
        a = isqrt(k)
        g = k-a*a
        if not g:
            continue
        good = (2*a*a) % g == 0
        orb = list(states(k, 0, 1, 1, 13 if k <= 100000 else 3))
        if not good:
            first_step(a, g, orb[1], orb[2], cases)
        if k > 100000:
            continue
        events, pairs = {}, []
        for i in range(1, 12):
            b, A, B, C, u = orb[i]
            _, H, J, L, w = orb[i+1]
            v = H//gcd(H, J)
            D, M = C+B*b-A*b*b, 2*A*b-B
            h = gcd(A, B)
            assert (B % A == 0) == (B == b*A)
            assert v == D//gcd(D, b*M) and v % w == 0
            assert J*J*A*D == M*M*H*L and (H*L//gcd(J*J, H*L)) % u == 0
            assert u == (A//h)//gcd(A//h, h)
            checks['steps'] += 1
            if good:
                continue
            pairs.append((u, v))
            minima[i] = min(minima.get(i, (u*v, k)), (u*v, k))
            if B % A:
                continue
            q = Fraction(A*b*b, C)
            assert u == 1 and (H, J, L) == (q.denominator, q.numerator, q.numerator)
            assert w == v > 1 and v % orb[i-1][-1] == 0
            checks['events'] += 1
            if events:
                gaps[i-max(events)] += 1
            else:
                first[i] += 1
            if i-2 in events:
                old = events[i-2]
                n, d, t = old.numerator, old.denominator, orb[i-1][0]
                assert q == Fraction((2*t*d-n)**2, d*(n*(1+t)-t*t*d))
                assert v % d == 0
                checks['gap2'] += 1
            events[i] = q
        if k in (7, 13, 33, 95, 186, 2345):
            print(k, 'G', g//gcd(g, a*a), 'events', events, 'pairs', pairs[:5])
        if k in (31, 133):
            i = 8 if k == 31 else 6
            print(k, 'i', i, 'Vprev,h,U,V', pairs[i-2][1], gcd(*orb[i][1:3]), *pairs[i-1])
    print('counts', checks, 'cases', cases, 'first', first, 'gaps', gaps)
    print('minima (product,k)', minima)


def arbitrary_orbits():
    fake = list(states(60, 5, 1, 7, 4))
    print('fake (b,A,B,C,U)', fake)
    assert [row[0] for row in fake] == [1, 1, 4, 6]
    assert [row[1:] for row in fake] == [(7, 10, 5, 7), (8, 4, 7, 1),
                                         (3, 12, 8, 1), (1, 6, 6, 1)]
    counts, lost, tails = Counter(), Counter(), Counter()
    for d in range(2, 60):
        for n in range(d+1, 600 if d < 40 else 360):
            rad = n*n+4*n*d
            if gcd(n, d) != 1 or isqrt(rad)**2 == rad:
                continue
            for s, (b, A, B, C, _) in enumerate(states(rad, n, 1, 2*d, 5)):
                if B % A:
                    continue
                q = Fraction(b*b*A, C)
                if n < 360:
                    counts[s] += 1
                    lost[s] += int(q.denominator % d != 0)
                tails[s] += int(d < 40 and q.denominator == 1)
                if (n, d) == (8, 7):
                    assert (s, q) == (2, 4)
                    print('alpha_8/7: first event distance, digit, Q', s, b, q)
                break
    print('alpha first events', counts, 'lost', lost, 'tails with d<40', tails)
    assert (lost[2], counts[2], lost[3], counts[3]) == (926, 967, 411, 430)
    assert sum(tails.values()) == 34


def extended_spacing():
    counts = Counter()
    for k in range(100001, 2500001):
        n = isqrt(k)**2
        g = k-n
        if not g or 2*n % g == 0:
            continue
        A, B, C = g, 2*n, n
        prev = 0
        for i in range(1, 9):
            if B % A == 0:
                counts[i] += 1
                assert i <= 5 and (not prev or i-prev == 2), (k, i, prev)
                prev = i
            b = (B+isqrt(B*B+4*A*C))//(2*A)
            A, B, C = C+b*(B-A*b), b*(2*A*b-B), A*b*b
    print('additional event indices', counts)


if __name__ == '__main__':
    arbitrary_orbits()
    real_orbits()
    extended_spacing()

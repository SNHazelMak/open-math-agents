"""Run from referee/ with Python 3 and SymPy. Does not import the author's code."""
import json
import sys
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement as words
from math import gcd, prod
from pathlib import Path

from sympy import factorint


@cache
def factors(n):
    return factorint(n)


def candidates(a, b, c, d):
    # Write W = h(ut+v), (u,v)=1. Then ut+v divides (2ac / gcd(2ac,h)) v^2.
    e, f, s = a*d+b*c, 2*b*d, 2*a*c
    h = gcd(e, f)
    u, v = e//h, f//h
    powers = defaultdict(int)
    for n, k in [(s//gcd(s, h), 1), (v, 2)]:
        for p, j in factors(n).items():
            powers[p] += k*j
    assert gcd(u, v) == 1
    left, right = [1], [1]
    for p, j in sorted(powers.items(), key=lambda z: -z[1]):
        if u % p:
            if len(left) > len(right):
                left, right = right, left
            left = [x*p**k for k in range(j+1) for x in left]
    table = defaultdict(list)
    for x in left:
        table[x % u].append(x)
    for y in right:
        for x in table.get(v*pow(y, -1, u) % u, ()):
            t = (x*y-v)//u
            q, r = divmod(s*t*t, h*x*y)
            if not r and q > t > 0:
                yield t, q


def trace_norm(word, q):
    # Represent each quotient by (u + v alpha_q)/d. Compare its value to
    # the requested digit and digit+1 by exact squares, independent of N.
    u, v, d = 0, 1, 1
    for i in range(len(word)-1, -1, -1):
        b = word[i]
        norm = u*u + q*v*(u-v)
        assert norm < 0 and v > 0
        u, v, d = -b*(norm+d*(u+q*v)), b*d*v, -norm
        h = gcd(u, v, d)
        u, v, d = u//h, v//h, d//h
        r = 2*b*d-2*u-q*v
        sq = v*v*q*(q+4)
        assert (r <= 0 or r*r < sq) and r+2*d > 0 and sq < (r+2*d)**2
        tr, nu = Q(2*u+q*v, d), Q(q*v*(v-u)-u*u, d*d)
        if i == 1:
            rho = tr/nu
            e, den = rho.numerator-rho.denominator, rho.denominator
            b1 = word[0]
            assert nu == Q(2*b1*den, den-(2*b1+1)*e)
            assert e != 0
    assert tr == 2*nu and nu == b1*(2-rho)/2
    return nu


def matrix(prefix):
    # Build the ordinary word by prepending digits and fold only at the end.
    a, b, c, d = 1, 0, 0, 1
    for digit in reversed(prefix):
        a, b, c, d = digit*(a+c), digit*(b+d), a, b
    return a, b, a+c, b+d


def extend(length, cap):
    count = 0
    best = None
    for prefix in words(range(1, cap+1), length-1):
        first = prefix[0]
        hits = [(t,q) for t,q in candidates(*matrix(prefix)) if t >= prefix[-1]]
        if length == 3:
            b, c = prefix
            assert hits == [(2*c*(b+1), 2*(b*c+b+c))]
        for t,q in hits:
            count += 1
            w = prefix + (t,)
            R = trace_norm(w, q)
            assert R.numerator > first**2 and R.denominator >= 2*first
            if first > 1:
                item = Q(R.numerator, first**2), w, q
                best = item if best is None else min(best, item)
    print("Extended scan:", length, cap, count, best, flush=True)


def run(length, cap):
    recorded = json.loads((Path(__file__).resolve().parents[1]/f"nodes_L{length}_{cap}.json").read_text())
    expected = {(tuple(w), q): Q(s) for w, q, s in recorded}
    assert len(expected) == len(recorded)
    stats = []
    other = []
    for prefix in words(range(1, cap+1), length-1):
        a, b, c, d = matrix(prefix)
        first = prefix[0]
        hits = 0
        for t, q in candidates(a, b, c, d):
            if t < prefix[-1]:
                continue
            hits += 1
            w = prefix+(t,)
            R = trace_norm(w, q)
            assert R == expected.pop((w, q))
            f, g = a*t+2*b, c*t+2*d
            n, den = R.numerator, R.denominator
            assert 1+1/R == Q(c*g, a*f) == Q(c*t, f)**2*Q(q+4, q)
            delta = prod(p**((k+1)//2) for p, k in factors(n).items())
            assert not any(x*x % n == 0 for x in range(1, first+1))
            assert den >= 2*first and n > first**2 and delta > first
            P = prod(prefix)
            assert P % gcd(a, c) == 0 and gcd(t, 2)*P % gcd(f, g) == 0
            if t*P == 2*b*d:
                assert q*P == 2*(a*d if length % 2 == 0 else b*c)
                assert 1+1/R == Q(d,b)**2*Q(q+4,q)**((-1)**length)
                if length == 3:
                    K = (first+1)*(prefix[1]+1)-1
                    assert Q(n, first**2) == Q(K+2, gcd(2*first**2, K))
                    assert prefix == (2,2) or n > 2*first**2
            else:
                assert length != 3
                other.append((Q(n, first**2), w, q))
            stats.append((first, Q(n, first**2), Q(delta, first), max(factors(n)) <= 2*R,
                          a//gcd(a,c*g) <= first**2, f//gcd(f,c*g) <= first**2))
        assert length != 3 or hits == 1
    assert not expected
    selected = [r for r in stats if r[0] >= 2]
    if stats:
        print("all-digit minima:", min(r[1] for r in stats), min(r[2] for r in stats))
    print(length, cap, len(stats), len(selected), len(other), min(other, default=None),
          *(min((r[j] for r in selected), default=None) for j in (1,2)),
          sum(r[3] for r in stats), *(sum(r[j] for r in selected) for j in (4,5)), flush=True)
    return len(stats), len(other)


if __name__ == "__main__":
    print("L cap count b>=2 non-dist min-other min-n min-delta D1 A F")
    counts = [run(*case) for case in [(2,300),(3,150),(4,40),(5,18),(6,11),(7,8)]]
    print("unique, non-distinguished:", *map(sum, zip(*counts)))
    print("Overlapping subsets:")
    for length, cap, large in [(3,40,150),(4,15,40)]:
        run(length, cap)
        def rows(bound):
            file = Path(__file__).resolve().parents[1]/f"nodes_L{length}_{bound}.json"
            return {(tuple(w), q, Q(r)) for w,q,r in json.loads(file.read_text())}
        assert rows(cap) < rows(large)
    if "--extend" in sys.argv:
        for case in [(3,400),(6,14),(7,14)]:
            extend(*case)

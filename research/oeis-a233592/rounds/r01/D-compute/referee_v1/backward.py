"""Rebuild both sets by transforming defining polynomials; no explore import."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement as monotone
import json
from math import prod
from pathlib import Path

from sympy import expand, factorint, isprime, symbols


def polynomial(q, digits):
    a, b, c = 1, -q, -q
    for d in reversed(digits):
        a, b, c = c, d * (b - 2*c), d*d * (a-b+c)
    return a, b, c


def symbolic():
    m = symbols("m")
    # h/m, gap, X numerator and denominator, Y numerator and denominator
    rows = [
        (4, 2, 2*m+3, 6*m+1, 1, 6*m+1),
        (12, 6, 4*(2*m+1), 10*m+11, 1, 10*m+11),
        (30, 18, 3*(15*m+11), 2*(40*m+21), 5, 4*(40*m+21)),
        (80, 48, 25*(5*m+3), 195*m+133, 5, 2*(195*m+133)),
        (208, 128, 16*(52*m+33), 1365*m+824, 13, 2*(1365*m+824)),
        (546, 336, 169*(13*m+8), 2*(1768*m+1109), 13, 4*(1768*m+1109)),
    ]
    for length, (h, gap, nx, dx, ny, dy) in enumerate(rows, 3):
        word = (1,) * (length-2) + (m, h*m)
        q = h*m + gap
        a, b, c = polynomial(q, word)
        assert expand(2*c - b) == 0
        assert expand(2*a*nx + b*dx) == 0
        assert expand(2*a*ny - (-1)**length * prod(word)*dy) == 0
        assert expand(nx*(nx+dx)*dy**2 - ny**2*dx**2*q*(q+4)) == 0
    print("symbolic identities verified:", len(rows))


def residual(q, digits):
    _, b, c = polynomial(q, digits)
    return 2*c - b


def solve(words):
    count, hits = 0, set()
    for word in words:
        count += 1
        intercept = residual(0, word)
        slope = residual(1, word) - intercept
        assert slope
        q, rem = divmod(-intercept, slope)
        if not rem and q > word[-1]:
            hits.add((q, word))
    print("tested", count, "distinct hits", len(hits))
    return hits


def small_box():
    for n in range(2, 8):
        for w in monotone(range(1, 6), n):
            for h in range(w[-1], 401):
                yield w + (h,)


def structured():
    ms = set(range(1, 51)) | {10**e+i for e in (4, 6, 8, 9, 10, 12)
                              for i in (-2, -1, 0, 1)}
    prefixes = set()
    for m in ms:
        for n in range(2, 8):
            prefixes.add((1,)*(n-1) + (m,))
            for f in (lambda i: m+i, lambda i: m*(i+1)):
                prefixes.add((1,) + tuple(f(i) for i in range(n-1)))
            for r in (1, 2, 3, 4):
                prefixes.add((1,) + tuple(m*r**i for i in range(n-1)))
            if n >= 4:
                prefixes.add((1, m, m) + (4*m,) * (n-3))
    for w in prefixes:
        z = w[-1]
        ends = set(range(z, min(50, 24*z+1)))
        for c in (1, 2, 3, 4, 5, 6, 8, 9, 12, 16, 30, 80, 208, 546):
            ends.update(c*z+s for s in (-2, -1, 0, 1, 2, 4, 8))
        for h in ends:
            if h >= z:
                yield w + (h,)


def check(r):
    q, w = r["q"], tuple(r["digits"])
    assert 3 <= len(w) <= 8 and tuple(sorted(w)) == w and 0 < w[0] <= w[-1] < q
    a, b, c = polynomial(q, w)
    assert 2*c == b and b*b - 4*a*c == prod(w)**2*q*(q+4)
    x, y = Q(-b, 2*a), Q(prod(w), 2*abs(a))
    assert x > 0 and x*(x+1) == y*y*q*(q+4)
    assert x == Q(r["X"]) and y == Q(r["Y"])
    n, d = x.as_integer_ratio()
    assert d == r["d"] and Q(d*d, n) == Q(r["d2_over_n"])
    # Directly test (ii), independently of the square-part characterization.
    assert not any(j*j % n == 0 for j in range(1, 2*n//d + 1))
    assert r["fails_ii"] is True and r["g"] is None
    factors = factorint(n)
    assert n < 2**64 and all(isprime(p) for p in factors)
    u = prod(p for p, e in factors.items() if e % 2)
    v = prod(p**(e//2) for p, e in factors.items())
    assert n == u*v*v and (u,v) == (r["n_squarefree_part"], r["n_square_part_root"])
    assert u*v == r["a_min"] and 0 < d-2*v == r["d_minus_2v"]
    return q, w


if __name__ == "__main__":
    symbolic()
    here = Path(__file__).resolve().parent
    original = json.loads((here.parent / "mining.json").read_text(encoding="utf8"))["mining"]
    rerun = json.loads((here / "mining-check.json").read_text(encoding="utf8"))["mining"]
    old = json.loads((here.parent / "results.json").read_text(encoding="utf8"))["mining"]
    assert original["records"] == rerun["records"]
    box, probes = solve(small_box()), solve(structured())
    recs = original["records"]
    keys = {check(r) for r in recs}
    assert keys == box | probes and len(recs) == len(keys)
    assert probes == {(r["q"], tuple(r["digits"])) for r in old["records"]}
    assert len(box) == original["exhaustive_record_count"]
    assert len(probes) == original["structured_record_count"]
    print("total, intersection, by length:", len(keys), len(box & probes), sorted(Counter(len(w) for q,w in keys).items()))
    print("over 1e9, maximum:", sum(q > 10**9 for q,w in keys), max(keys))
    print("d^2<=4n:", [(q,w) for q,w in keys if (x:=Q(-polynomial(q,w)[1],2*polynomial(q,w)[0])).denominator**2 <= 4*x.numerator])
    margin = min(r["d_minus_2v"] for r in recs)
    print("min margin:", margin, [(r["q"],r["digits"]) for r in recs if r["d_minus_2v"]==margin])

"""Independent exact checks for the r10 T2 report; run with py -X utf8 -B."""
import ast
from collections import Counter
from fractions import Fraction as F
from itertools import chain
from math import gcd, isqrt
from pathlib import Path
import sys


def logs():
    src = Path(__file__).resolve().parents[1] / "s2"
    records = [src / "pellside_1500.txt", *sorted(src.glob("ps_*.txt"))]
    counts, strict, last = Counter(), Counter(), 1500
    for path in records:
        if path != records[0]:
            _, lo, hi = path.stem.split("_")
            assert int(lo) == last + 1
            last = int(hi)
        a, b = path.read_text(encoding="utf-8-sig").splitlines()[:2]
        tally, z = a.split("by L: ")[1].split("  with z integral: ")
        assert not ast.literal_eval(z)
        counts.update(dict(ast.literal_eval(tally)))
        strict.update(dict(ast.literal_eval(b.split(": ")[1])))
    assert last == 5000
    print("logs", counts, strict, sum(counts.values()))


def orbits(amax):
    events, strict, rcf = Counter(), Counter(), Counter()
    # Compute the square part by sieving multiples of squares in increasing order.
    top = (amax + 1)**2
    j = [1] * top
    for v in range(2, amax + 1):
        for k in range(v*v, top, v*v):
            j[k] = v
    extra = (164492, 331102, 577344, 1324408, 6354455, 10140599, 13889389, 641474)
    for k in chain((n for n in extra if n >= top), range(5, top)):
        a = isqrt(k)
        if a*a == k or (2*a*a) % (k-a*a) == 0:
            continue
        A, B, C, D, prod, b = 1, 0, 0, 1, 1, a
        w = []
        if a <= 150:
            # Regular CF until the denominator is too large, no fixed cutoff.
            rp, rq, p, h, m, d = 0, 1, 1, 0, 0, 1
            convergents = set()
        for i in range(1, 11):
            w.append(b)
            A, B, C, D = A*b+B, A*b, C*b+D, C*b
            prod *= b
            eps = -1 if i % 2 else 1
            norm = eps*(A*A - k*C*C)
            assert norm > 0
            # Invert the prefix matrix at sqrt(k), instead of iterating the surd.
            X = eps*(k*C*D - A*B)
            b = (X + isqrt(k*prod*prod)) // norm
            assert b >= w[-1]
            if i < 4:
                continue
            g = gcd(A, C)
            N, den, R = A//g, C//g, norm//(g*g)
            if a <= 150 and i <= 8:
                while h <= den:
                    c = (a+m)//d
                    rp, rq, p, h = p, h, c*p+rp, c*h+rq
                    convergents.add((p, h))
                    m = c*d-m
                    d = (k-m*m)//d
                if (N, den) in convergents:
                    rcf[i] += 1
            if i <= 9 and a <= 1200:
                assert prod % C if eps < 0 else (prod*j[k]) % A
            q, rem = divmod(4*min(A*A, k*C*C), norm)
            if rem:
                continue
            assert 4*k % R == 0
            assert (q + (4 if eps < 0 else 0)) % (den*den) == 0
            assert X*4*A*C == prod*(q + (4 if eps > 0 else 0))*norm - 4*A*D*norm
            assert 16*A*A*C*C*k == norm*norm*q*(q+4)
            beta = F(prod*(q + (2 if eps > 0 else 0))-2*A*D, 2*A*C)
            newton = F(2*A*prod-D*norm, C*norm) if eps < 0 else F(2*k*C*prod-B*norm, A*norm)
            assert beta == newton and beta.denominator > 1
            if k in extra or k in (857, 1138, 11810, 15358):
                print(k, i+1, w, "N,h,R", N, den, R, "beta", beta, "next", b)
            if k in extra and a >= amax + 1:
                continue
            events[i+1] += 1
            if all(x < y for x, y in zip(w[1:], w[2:])):
                strict[i+1] += 1
    print("orbit counts", events, strict, rcf)


if __name__ == "__main__":
    logs()
    orbits(int(sys.argv[1]))

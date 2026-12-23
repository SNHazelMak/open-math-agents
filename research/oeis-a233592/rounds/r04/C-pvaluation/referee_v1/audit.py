"""Independent referee audit for r04 C-pvaluation.

Words are generated as nondecreasing inner words (b_1..b_{L-1}); the H1 matrix is built
literally from the Lean recursion with w = (m=1, b_1, ..., b_{L-1}); t = G/delta and
q = H t/(E+delta) with exact divisibility; rho = k/m^2 is taken from the radicand
equation k C (C t + 2 D) = A (A t + 2 B), NOT from the closed forms in the report.
Continuants al_i, ga_i are computed separately (b_0 = 1 convention) for the claims.
"""
import sys
from fractions import Fraction as Fr
from math import gcd
from sympy import factorint


def lean_matrix(w):
    A, B, C, D = 1, 0, 0, 1
    for x in w:
        A, B, C, D = A * x + B, A * x, C * x + D, C * x
    return A, B, C, D


def conts(word):
    al, ga = [1, 1], [0, 1]
    bs = [1] + list(word)
    for j in range(1, len(word) + 1):
        al.append(bs[j] * al[j] + bs[j - 1] * al[j - 1])
        ga.append(bs[j] * ga[j] + bs[j - 1] * ga[j - 1])
    return al, ga


def v(l, x):
    x = abs(x)
    if x == 0:
        return 10 ** 9
    e = 0
    while x % l == 0:
        x //= l
        e += 1
    return e


def m0(n):
    r = 1
    for pr, e in factorint(n).items():
        r *= pr ** ((e + 1) // 2)
    return r


def word_data(word):
    """Return dict or None if not a distinguished H1 word (ordered, t<q, b_{L-1}<=t)."""
    L = len(word) + 1
    A, B, C, D = lean_matrix([1] + list(word))
    E, G, H = A * D + B * C, 2 * B * D, 2 * A * C
    dl = abs(A * D - B * C)
    if G % dl:
        return None
    t = G // dl
    if (H * t) % (E + dl):
        return None
    q = H * t // (E + dl)
    if not (word[-1] <= t < q):
        return None
    rho = Fr(A * (A * t + 2 * B), C * (C * t + 2 * D))
    al, ga = conts(word)
    p = 1
    for x in word[:-1]:
        p *= x
    return dict(L=L, t=t, q=q, rho=rho, den=rho.denominator, A=al[L], g=ga[L],
                ap=al[L - 1], gm=ga[L - 1], p=p)


def words(L, B, Blast):
    def rec(pre):
        if len(pre) == L - 1:
            yield tuple(pre)
            return
        lo = pre[-1] if pre else 1
        hi = Blast if len(pre) == L - 2 else B
        for x in range(lo, hi + 1):
            yield from rec(pre + [x])
    yield from rec([])


def audit(L, B, Blast):
    n = 0
    c7fail = []
    hits = 0
    for w in words(L, B, Blast):
        d = word_data(w)
        if d is None:
            continue
        n += 1
        den, gm, ap, p, A, g, q = d['den'], d['gm'], d['ap'], d['p'], d['A'], d['g'], d['q']
        b1 = w[0]
        mu = m0(den)
        if mu <= b1:
            hits += 1
            print("HIT", w, q, den)
        primes = set(factorint(den)) | set(factorint(gm)) | set(factorint(p)) | set(factorint(ap)) | {2}
        if L % 2 == 0:
            # closed form cross-check
            assert d['rho'] == Fr(ap * (ap * g + 2 * p), g * gm * gm)
            assert A * gm - ap * g == p
            R = gm // gcd(gm, p)
            assert R >= 2 or L < 4
            assert den % (R * R) == 0, (w, R, den)
            for l in primes:
                if v(l, gm) > v(l, p):
                    assert v(l, den) == 2 * (v(l, gm) - v(l, ap)), (w, l)
            # C7 dichotomy (author's form): R > b1 or m0(part of den coprime to 2p) > b1
            fd = factorint(den)
            new = 1
            for l, e in fd.items():
                if l != 2 and p % l:
                    new *= l ** e
            if R <= b1 and m0(new) <= b1:
                c7fail.append((w, q, R, den, fd))
        else:
            assert d['rho'] == Fr(A * ap * ap, gm * (A * gm + 2 * p))
            assert ap * g - A * gm == p
            for l in primes | set(factorint(q)) | set(factorint(q + 4)):
                pred = 2 * (v(l, gm) - v(l, ap)) + v(l, q + 4) - v(l, q)
                assert v(l, den) == max(0, pred), (w, l)
            # also known r01 form rho = (al'/gam)^2 q/(q+4)
            assert d['rho'] == Fr(ap * ap, gm * gm) * Fr(q, q + 4)
    print(f"L={L} B={B} Blast={Blast} distinguished={n} (ii)-hits={hits} C7-failures={len(c7fail)}")
    for x in c7fail[:20]:
        print("  C7FAIL", x)
    return c7fail


if __name__ == "__main__":
    audit(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))

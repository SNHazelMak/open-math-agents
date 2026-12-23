"""Affine digits on the six odd L=4 depth-4 classes, and gcd(c, digit) bounds.

fixed_divisor: gcd(c, q+r) divides r(r-4).
A digit M = A*q + B = A*(q + B/A) when A divides B in Q; write M = (alpha*q + beta)/gamma
in lowest terms and reduce gcd(c, M) to a gcd(c, q+r) after clearing the constant factor.
"""
from fractions import Fraction as F
from itertools import zip_longest
from math import floor, ceil, gcd


def sub(p, r):
    return [a - b for a, b in zip_longest(p, r, fillvalue=F(0))]


def prod(p, r):
    out = [F(0)] * (len(p) + len(r) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(r):
            out[i + j] += a * b
    return out


def affine(a, b):
    return [a, b - 2 * a, a]


def enclose(p, t):
    return sum(abs(c) * t ** i for i, c in enumerate(p))


def shape(p, r, t):
    a = p[0] / r[0]
    b = 2 * a + (p[1] - a * (r[1] if len(r) > 1 else 0)) / r[0]
    rem = sub(p, prod(affine(a, b), r))
    assert rem[:2] == [0, 0]
    low = abs(r[0]) - enclose([0] + r[1:], t)
    assert low > 0
    e = t * enclose(rem[2:], t) / low
    bias = rem[2] * (1 if r[0] > 0 else -1)
    tail = enclose([0] + rem[3:], t)
    return a, b, -e if bias < tail else F(0), e if bias > -tail else F(0)


def coset(a, b, s, n, lo, hi):
    r0 = a * s + b
    d = (a * n).denominator
    for j in range(ceil((lo - r0) * d), floor((hi - r0) * d) + 1):
        h = r0 + F(j, d)
        k = j * pow((a * n).numerator, -1, d) % d
        yield h, s + k * n, n * d


def fixed_of_linear(A, B):
    """M = A*q + B, A,B rational, M integral on the class.
    Return an integer K such that gcd(c, M) divides K, for every odd q with
    c^2 u = q(q+4) and M(q) != 0.
    """
    # M = (a q + b)/g with a,b,g integers, gcd(a,b,g)=1, g>0.
    g = (A.denominator * B.denominator) // gcd(A.denominator, B.denominator)
    # better: write A=a1/a2, B=b1/b2
    a1, a2 = A.numerator, A.denominator
    b1, b2 = B.numerator, B.denominator
    # M = (a1 b2 q + b1 a2) / (a2 b2)
    num_a = a1 * b2
    num_b = b1 * a2
    den = a2 * b2
    g0 = gcd(gcd(abs(num_a), abs(num_b)), den)
    num_a, num_b, den = num_a // g0, num_b // g0, den // g0
    # M = (num_a q + num_b) / den, and den | (num_a q + num_b) on the class.
    # gcd(c, M) = gcd(c, (num_a q + num_b)/den). Since den may share factors
    # with c, bound by gcd(c, num_a q + num_b) which divides a constant if
    # we invert num_a mod the part coprime to num_a.
    # Let d | c and d | M. Then d | (num_a q + num_b) * (M's denominator inverse)? 
    # Safer exact statement used in the report:
    # If d | c and d | (num_a q + num_b) and gcd(d, num_a)=1, then d | (q + num_b*num_a^{-1}),
    # hence d | remainder. If gcd(d, num_a)>1, that part divides num_a.
    # So every prime power in gcd(c, num_a q + num_b) either divides num_a or
    # divides the fixed remainder of q(q+4) at the root of num_a q + num_b = 0.
    # Remainder: q = -num_b/num_a, q(q+4) = (-num_b/num_a)(-num_b/num_a + 4)
    # = num_b (num_b - 4 num_a) / num_a^2.
    # Thus if d | c, d | (num_a q + num_b), gcd(d, num_a)=1, then d^2 | num_b(num_b-4 num_a)
    # after clearing, actually d | num_b(num_b - 4 num_a).
    rem = abs(num_b * (num_b - 4 * num_a))
    # gcd(c, M) divides den? No. M = N/den with N=num_a q+num_b.
    # d | M and d | c: since M = N/den and d may not be coprime to den.
    # Write d = d1 d2 with d1 | den and d2 coprime to den. Then d2 | N.
    # d1 | den, so d1 is bounded by den.
    # d2 | N and d2 | c, gcd(d2, num_a) may be >1.
    # Split d2 = e1 e2, e1 | num_a, e2 coprime to num_a, then e2 | rem.
    # Hence d | (den * num_a * rem) / some square factors we do not need.
    # A uniform bound: gcd(c, N) | (num_a * rem / gcd(num_a, rem))? Not always
    # if high powers. Use: any prime p | gcd(c,N) has p | num_a or p | rem.
    # For the integer gcd bound that always divides, take
    # K = den * abs(num_a) * rem, which is divisible by every such d? 
    # d | c and d | M = N/den. Let d' = d / gcd(d, den). Then d' | N, and d' | c.
    # d' | (abs(num_a) * rem) is NOT true for powers, but d' 's radical divides
    # num_a * rem. For a divisibility bound sufficient for "c' | constant",
    # we record (den, num_a, rem) separately.
    return den, num_a, num_b, rem


def main():
    L, cutoff, depth = F(4), 10000, 4
    leaves = []

    def rec(s, n, p, r, path, digits):
        t = F(1, cutoff)
        a, b, el, eu = shape(p, r, t)
        B = cutoff / L - 2
        if len(path) == depth:
            leaves.append((s, n, path, digits))
            return
        for h, ss, nn in coset(a, b, s, n, max(B / (B + 1) - eu, F(2)) if not path else B / (B + 1) - eu,
                               max(a * L, (a * cutoff + b + eu) / (B + 1)) - el):
            # only interior
            M_A, M_B = a, b - h
            u = prod(affine(a, b - h), r)
            v = sub(p, u)
            assert v[0] == 0
            rec(ss, nn, u, v[1:], path + (h,), digits + ((M_A, M_B, h),))

    rec(1, 2, [F(1), F(-1)], [F(1)], (), ())
    print("leaves", len(leaves))
    for s, n, path, digits in leaves:
        print(f"q ≡ {s} mod {n}")
        bound = 1
        for i, (A, B, h) in enumerate(digits):
            den, na, nb, rem = fixed_of_linear(A, B)
            # constant bound for the radical of gcd(c, digit)
            K = abs(den * na * rem)
            # remove squares? keep K
            bound = abs(bound * K // gcd(bound, K)) if False else bound * (abs(K) // gcd(bound, abs(K)) if K else 1)
            print(f"  digit[{i}] = ({A})*q + ({B})  h={h}  den={den} na={na} nb={nb} rem={rem}")
        print(f"  product-of-bounds radical seed {bound}")


if __name__ == "__main__":
    main()

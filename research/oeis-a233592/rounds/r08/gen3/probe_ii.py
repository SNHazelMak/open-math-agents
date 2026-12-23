"""Condition (i) words: does den(X) have a prime factor > 2X, or is 2X<1?"""
from fractions import Fraction as F
from math import gcd, isqrt

def primes_over(n, bound):
    n = abs(int(n))
    p = 2
    big = []
    while p * p <= n:
        if n % p == 0:
            if p > bound:
                big.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1 and n > bound:
        big.append(n)
    return big

def backward_word(q, digs):
    # digs = b1..b_{N-1} in forward order; apply inverse from alpha backward
    # x = u + v S, S^2 = q(q+4), alpha = q/2 + S/2
    S2 = q * (q + 4)
    u, v = F(q, 2), F(1, 2)
    for b in reversed(digs):
        # x_prev = b(1 + 1/x) = b (x+1)/x
        # x = u + v S
        # 1/x = (u - v S)/(u^2 - v^2 S2)
        nrm = u * u - v * v * S2
        inv_u, inv_v = u / nrm, -v / nrm
        u, v = b * (1 + inv_u), b * inv_v
    # x = X + Y S? We stored u + v S, and alpha = q/2 + S/2, so
    # u + v S = X + Y (q + S)/2 = X + Y q/2 + Y S/2
    # hence Y = 2v, X = u - v q
    # x = u + v S. Chain X is the rational part u. Condition (i): N(2x+1)=1.
    X = u
    cond = (2 * u + 1) ** 2 - (2 * v) ** 2 * S2 - 1
    return X, v, cond

def minimal_a(n):
    n = abs(int(n))
    a = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            a *= p ** ((e + 1) // 2)
        p += 1 if p == 2 else 2
    if n > 1:
        a *= n
    return a

def scan(qmax, L, bmax):
    # nondecreasing words of length L, digits <= bmax, last digit < q, q > last
    hits_i = 0
    lemma_fail = []
    ii_hits = []
    def rec(prefix):
        nonlocal hits_i
        if len(prefix) == L:
            for q in range(prefix[-1] + 1, qmax + 1):
                X, Y, cond = backward_word(q, prefix)
                if cond == 0 and X > 0 and Y > 0:
                    hits_i += 1
                    n, d = X.numerator, X.denominator
                    g = gcd(n, d)
                    n, d = n // g, d // g
                    twoX = 2 * X
                    big_d = primes_over(d, float(twoX))
                    big_n = primes_over(n, float(twoX))
                    if not (twoX < 1 or big_n):
                        if len(lemma_fail) < 12:
                            lemma_fail.append((prefix, q, str(X), n, d, float(twoX), big_d))
                    # condition (ii)
                    if minimal_a(n) <= twoX:
                        ii_hits.append((prefix, q, str(X), minimal_a(n), float(twoX)))
            return
        lo = prefix[-1] if prefix else 1
        for b in range(lo, bmax + 1):
            rec(prefix + [b])
    rec([])
    print("L", L, "bmax", bmax, "qmax", qmax, "(i) hits", hits_i)
    print("lemma fails", lemma_fail)
    print("(ii) successes", ii_hits)

if __name__ == "__main__":
    scan(60, 3, 15)
    scan(40, 4, 6)

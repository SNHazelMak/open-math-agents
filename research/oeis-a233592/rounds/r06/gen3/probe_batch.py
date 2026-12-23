"""Batch falsification tests for candidate lemmas."""
from fractions import Fraction as F
import math

def isqrt(n):
    return int(math.isqrt(n))

def sqfree_c(n):
    c, u, p = 1, abs(n), 2
    while p * p <= u:
        if u % p == 0:
            e = 0
            while u % p == 0:
                u //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2:
                u *= p
        p += 1 if p == 2 else 2
    return c, u

# --- Test A: odd prime p|c, p not dividing j, divides some digit b<=q ---
def orbit_digits(q, c, u, j, steps=12, bcap=10**9):
    A, B, C = 0, j, 1  # (A + B sqrt(u))/C, k=j^2 u so sqrt(k)=j sqrt(u)
    digs = []
    for i in range(steps):
        if C < 0:
            A, B, C = -A, -B, -C
        s = isqrt(B * B * u)
        b = (A + s) // C
        def ok(m):
            left = m * C - A
            right = (m + 1) * C - A
            left_ok = left < 0 or left * left <= B * B * u
            right_ok = right > 0 and right * right > B * B * u
            return left_ok and right_ok
        if not ok(b):
            if ok(b + 1):
                b += 1
            elif ok(b - 1):
                b -= 1
            else:
                break
        if b > bcap:
            break
        digs.append(b)
        if b > q:
            break
        Fb = b * C - A
        den = B * B * u - Fb * Fb
        if den == 0:
            break
        nA, nB, nC = b * C * Fb, b * C * B, den
        g = math.gcd(math.gcd(abs(nA), abs(nB)), abs(nC))
        A, B, C = nA // g, nB // g, nC // g
    return digs

def odd_primes(m):
    m = abs(m)
    ps, p = [], 3
    while p * p <= m:
        if m % p == 0:
            ps.append(p)
            while m % p == 0:
                m //= p
        p += 2
    if m > 2:
        ps.append(m)
    return ps

p_divides_digit = 0
p_checked = 0
p_examples = []
for q in range(2, 80):
    N = q * (q + 4)
    c, u = sqfree_c(N)
    if u == 1 or c > 40:
        continue
    for j in range(1, c):
        if (j * q) % c == 0:
            continue
        digs = orbit_digits(q, c, u, j, steps=8)
        for p in odd_primes(c):
            if j % p == 0:
                continue
            p_checked += 1
            if any(d % p == 0 for d in digs):
                p_divides_digit += 1
                if len(p_examples) < 6:
                    p_examples.append((q, c, u, j, p, digs[:8]))
print("TEST A prime-of-c divides a digit:", p_divides_digit, "/", p_checked)
print(" examples", p_examples[:4])

# --- Test B: condition (i) for odd q, and lambda<=q, den primes vs digits ---
def search_i(q, L):
    D = q * (q + 4)
    hits = []
    def rec(prefix, lo):
        if len(prefix) == L:
            u, v = F(q, 2), F(1, 2)
            states = [(u, v)]
            for b in reversed(prefix):
                nrm = u * u - v * v * D
                iu, iv = u / nrm, -v / nrm
                u, v = b * (1 + iu), b * iv
                states.append((u, v))
            x, y = u, v
            if (2 * x + 1) ** 2 - 4 * y * y * D == 1:
                states.reverse()
                lams = [s[0] / s[1] for s in states]
                hits.append((prefix, lams, x))
            return
        # bound branching: for L>=4 only small q
        for b in range(lo, q):
            rec(prefix + [b], b)
    rec([], 1)
    return hits

odd_hits = []
lam_over = []
den_avoids = []
all_hits = 0
for L, qmax in ((3, 36), (4, 18)):
    for q in range(2, qmax):
        hits = search_i(q, L)
        for digs, lams, x in hits:
            all_hits += 1
            if q % 2 == 1:
                odd_hits.append((q, digs, [str(t) for t in lams]))
            if any(t > q for t in lams):
                lam_over.append((q, digs))
            # denominator primes vs digits and q
            for lam in lams:
                den = lam.denominator
                m = den
                p = 2
                while p * p <= m:
                    if m % p == 0:
                        if all(d % p != 0 for d in digs) and q % p != 0:
                            den_avoids.append((p, q, digs, str(lam)))
                        while m % p == 0:
                            m //= p
                    p += 1 if p == 2 else 2
                if m > 1 and all(d % m != 0 for d in digs) and q % m != 0:
                    den_avoids.append((m, q, digs, str(lam)))
print("TEST B (i)-hits", all_hits, "odd-q hits", len(odd_hits), "lam>q", len(lam_over))
print(" odd examples", odd_hits[:6])
print(" den prime avoids digits and q:", len(den_avoids), den_avoids[:6])

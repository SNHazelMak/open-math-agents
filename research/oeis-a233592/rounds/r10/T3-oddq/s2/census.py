"""Far-box census inside the six odd L=4 classes, and the fixed-divisor check.

py -X utf8 -B census.py
"""
from math import isqrt, gcd


def v2(n):
    n = abs(n)
    e = 0
    while n and n % 2 == 0:
        n //= 2
        e += 1
    return e


def sqfree(n):
    c, u, x, p = 1, 1, n, 2
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2:
                u *= p
        p = 3 if p == 2 else p + 2
    if x > 1:
        r = isqrt(x)
        if r * r == x:
            c *= r
        else:
            u *= x
    return c, u


def check_fixed(max_q=3000):
    fails = 0
    n = 0
    for q in range(1, max_q + 1, 2):
        c, u = sqfree(q * (q + 4))
        assert c * c * u == q * (q + 4)
        for r in range(-12, 13):
            d = gcd(c, q + r)
            if d == 0:
                continue
            if (r * (r - 4)) % d != 0:
                fails += 1
            n += 1
    return n, fails


CLASSES = [
    (5, 10, -1, "h2"),
    (23, 30, -1, "h2"),
    (51, 70, -1, "h2"),
    (485, 1110, -2, "h3"),
    (215, 1110, -2, "h3"),
    (1055, 1110, -2, "h3"),
]


def census(max_q=20000):
    out = []
    for s, n, r, tag in CLASSES:
        total = 0
        far = 0
        c_div_t = 0
        cprime_small = 0
        parity = [0, 0]
        q = s
        if q < 15:
            q += n * ((15 - q + n - 1) // n)
        while q <= max_q:
            if q % 2 == 0 or q % n != s % n:
                q += n
                continue
            c, u = sqfree(q * (q + 4))
            if u % 8 != 5 or c % 2 == 0:
                raise SystemExit((q, c, u))
            t = q + r
            for j in range(1, c):
                if (j * q) % c == 0:
                    continue
                total += 1
                k = j * j * u
                m = isqrt(k)
                w = j * (q + 2) - c * m
                if not (2 * j < w <= c + 1 and (c * m) % w != 0 and 4 * w > 13 * j):
                    continue
                far += 1
                cp = c // gcd(c, j)
                if t % cp == 0:
                    c_div_t += 1
                if cp in (3, 5):
                    cprime_small += 1
                parity[(v2(j) + v2(m)) % 2] += 1
            q += n
        out.append((tag, s, n, total, far, c_div_t, cprime_small, parity))
    return out


def main():
    n, fails = check_fixed()
    print("fixed_divisor_tests", n, "fails", fails)
    for row in census():
        print("class", row)
    print("CENSUS_DONE")


if __name__ == "__main__":
    main()

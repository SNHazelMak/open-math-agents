"""Track v2(B) of the integer quadratic A x^2 = B x + C on odd-q orbits.

Hypothesis under test: after the first digit, v2(B) stays odd on every
non-hitting orbit, while a hypothetical odd hit has reduced B = q with
v2(B) = 0. If the parity is invariant, R2.H1 follows.
"""
from math import isqrt, gcd


def v2(n):
    if n == 0:
        return 10**6
    n = abs(n)
    e = 0
    while n % 2 == 0:
        n //= 2
        e += 1
    return e


def sqfree(n):
    c = 1
    u = 1
    x = n
    p = 2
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


def orbit_B(q, j, steps=12):
    c, u = sqfree(q * (q + 4))
    k = j * j * u
    m = isqrt(k)
    A, B, C = 1, 0, k
    rows = []
    x_num_s = 0  # not used
    # digits via exact floor of the positive root of A x^2 - B x - C = 0
    for i in range(steps):
        # root = (B + sqrt(B^2+4AC))/(2A)
        disc = B * B + 4 * A * C
        s = isqrt(disc)
        assert s * s < disc  # irrational
        # floor((B+s)/(2A)) but s = isqrt(disc) < sqrt(disc), so
        # floor((B+sqrt)/(2A)) = floor((B+s)/(2A)) or one more if the
        # fractional part crosses. Use integer comparison.
        # Let b be the largest integer with A b^2 <= B b + C, i.e.
        # the floor of the positive root.
        # binary search
        lo, hi = 0, (abs(B) + s) // (2 * A) + 2
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if A * mid * mid <= B * mid + C:
                lo = mid
            else:
                hi = mid - 1
        b = lo
        if b > q:
            rows.append(("escape", i, b, v2(B)))
            break
        A2 = B * b + C - A * b * b
        B2 = b * (2 * A * b - B)
        C2 = A * b * b
        g = gcd(gcd(abs(A2), abs(B2)), abs(C2))
        assert A2 > 0 and C2 > 0
        rows.append((i, b, v2(A), v2(B), v2(C), v2(g), v2(B2) - v2(g)))
        A, B, C = A2 // g, B2 // g, C2 // g
    return c, u, k, m, rows


def main():
    odd_after = 0
    even_after = 0
    flips = 0
    samples = 0
    first_even = None
    for q in range(5, 400, 2):
        c, u = sqfree(q * (q + 4))
        if c < 3:
            continue
        for j in (1, 2, max(1, c // 2), c - 1):
            if j >= c or (j * q) % c == 0:
                continue
            c2, u2, k, m, rows = orbit_B(q, j, 8)
            samples += 1
            # parity of v2(B) after each successful step
            pars = []
            for row in rows:
                if row[0] == "escape":
                    break
                pars.append(row[6] % 2)  # reduced v2(B) after the step
            if not pars:
                continue
            if pars[0] != 1 and first_even is None:
                first_even = (q, j, rows[0])
            if any(p == 0 for p in pars):
                even_after += 1
                if flips < 8:
                    print("even B val", q, j, rows)
                    flips += 1
            else:
                odd_after += 1
    print("samples", samples, "stayed_odd", odd_after, "saw_even", even_after, "first_even", first_even)
    # hypothetical hit state
    print("hit v2(B)=", v2(45))


if __name__ == "__main__":
    main()

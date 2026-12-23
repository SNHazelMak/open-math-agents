"""Does any prime persist in den(Q_i)? Track radical of den(Q) over long orbits."""
from math import isqrt, gcd
from fractions import Fraction as F

def rad_den(q):
    n = q.denominator
    ps = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        ps.append(n)
    return ps

def orbit_Q(k, steps):
    a = isqrt(k)
    g = k - a * a
    A, B, C = g, 2 * a * a, a * a
    gg = gcd(gcd(A, B), C)
    A, B, C = A // gg, B // gg, C // gg
    dens = []
    for i in range(steps):
        tau = F(B, A)
        nu = F(C, A)
        Q = tau * tau / nu
        dens.append(Q.denominator)
        D = B * B + 4 * A * C
        w = (B + isqrt(D)) // (2 * A)
        A2 = C + B * w - A * w * w
        B2 = w * (2 * A * w - B)
        C2 = A * w * w
        g2 = gcd(gcd(abs(A2), abs(B2)), abs(C2))
        A, B, C = A2 // g2, B2 // g2, C2 // g2
    return dens

def main():
    # for each nongood k<=200, steps=40, see if intersection of rad(den Q) over last 10 steps is nonempty
    # and whether a prime of den(Q_2) survives to the end
    survive = 0
    die = 0
    ex_die = []
    ex_live = []
    for k in range(2, 300):
        a = isqrt(k)
        if a * a == k:
            continue
        g = k - a * a
        if (2 * a * a) % g == 0:
            continue
        dens = orbit_Q(k, 24)
        # primes in den at step 2 (index 2)
        p2 = set(rad_den(F(1, dens[2]))) if False else set(rad_den(F(dens[2], 1)))
        # wait rad of the denominator integer
        p_early = set(rad_den(F(1, 1)))  # dummy
        def rad(n):
            return set(rad_den(F(n, 1))) if n != 1 else set()
        # rad_den expects a Fraction and reads .denominator. Fix:
        early = set(rad_den(F(1, dens[1])))
        late = set(rad_den(F(1, dens[-1])))
        inter = early & late
        if inter:
            survive += 1
            if len(ex_live) < 5:
                ex_live.append((k, sorted(inter), dens[1], dens[-1]))
        else:
            die += 1
            if len(ex_die) < 8:
                ex_die.append((k, sorted(early), dens[1], dens[-1]))
    print("early_prime_survives_to_step24", survive, "dies", die)
    print("live", ex_live)
    print("die", ex_die)
    # detailed k=7,13
    for k in (7, 13, 19, 33):
        dens = orbit_Q(k, 16)
        print("k", k, dens)

if __name__ == "__main__":
    main()

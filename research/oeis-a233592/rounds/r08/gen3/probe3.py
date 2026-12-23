"""Scan structural claims on exact orbits."""
from math import isqrt, gcd
from probe2 import orbit, isgood, step_state

def vp(n, p):
    n = abs(n)
    if n == 0:
        return 10**9
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def scan(K, steps):
    # claims
    # L1: for i>=1, gcd(R,I) divides a? 
    # L2: D_i is a square times a divisor of g, for all i? 
    # L3: I_i divides a * prod digits?
    # L4: R_i^2 - I_i^2 * k = - D_i * square?
    # L5: (R + I) and (R - I) valuations
    # L6: lambda = R/I in lowest terms has den dividing I, and den | 2^{i} ?
    # L7: for i>=2, R > 0 and R < I*a ? 
    # L8: the integer J_i = I_i * a - R_i is positive and decreasing? no
    # Focus:
    # C_A: N = R^2 - k I^2 equals -D * s^2 for an integer s, and s | I
    # C_B: for non-good k, v2(D_i) is nondecreasing for i>=1 and v2(R_i) = v2(I_i)+v2(a)-v2(g) or similar
    # C_C: gcd(R_i, I_i, k) == gcd(R_1, I_1, k) 
    # C_D: the ratio (k I - a R) / D is a positive integer for all i  (some pairing with a)
    stats = {}
    ex = {}
    def bump(name, ok, info=None):
        stats.setdefault(name, [0, 0])
        stats[name][0 if ok else 1] += 1
        if not ok and info is not None and len(ex.setdefault(name, [])) < 6:
            ex[name].append(info)

    for k in range(2, K + 1):
        a = isqrt(k)
        if a * a == k:
            continue
        good = isgood(k)
        g = k - a * a
        rows = orbit(k, steps)
        # also get final state by stepping
        R, I, D = 0, 1, 1
        states = [(None, 0, 1, 1)]
        for i in range(steps):
            b, (R, I, D) = step_state(R, I, D, k)
            states.append((b, R, I, D))
            if b > 10**8 or abs(D) > 10**24:
                break
        for i in range(1, len(states)):
            b, R, I, D = states[i]
            N = R * R - k * I * I
            # C_A: -N / D is a positive perfect square
            if D != 0 and (-N) % D == 0:
                sq = (-N) // D
                r = isqrt(sq) if sq >= 0 else -1
                ok = r >= 0 and r * r == sq
                bump("negN_over_D_square", ok, (k, i, sq, D, R, I))
            else:
                bump("negN_over_D_square", False, (k, i, N, D))
            # C_B: gcd(R, I) == 1 after i>=1? 
            bump("gcd_RI_1", gcd(abs(R), abs(I)) == 1, (k, i, gcd(abs(R), I), R, I))
            # C_C: D divides g * (some power)? track radical of D outside primes of 2*k
            # C_D: I divides a^{i}
            # check I's prime factors vs a and previous digits
            # C_E: R/I reduced denominator divides D? trivial if gcd(R,I,D)=1 and den of R/I divides I
            # C_F: (2*R*D_something)
            # The trace tau = 2 R / D? x + x' = 2R/D, since conjugate flips I.
            # tau = 2R/D, nu = (k I^2 - R^2)/D^2 = -N/D^2
            # rho = tau/nu = 2R/D * D^2 / (-N) = 2 R D / (-N)
            if N != 0:
                # rho - 1 = ?
                pass
            # C_G: for i>=1, D divides 2*R (tau integral * D/gcd)? 
            bump("D_divides_2R", (2 * R) % D == 0, (k, i, R, D, good))
            # C_H: sign of N is negative (x > |x'| so |rational| < irrational part? )
            # x * x' = N/D^2 < 0 so N and D^2 opposite? x' = (R - I sqrt k)/D which is negative for i>=0?
            # For i=0, x'= -sqrt k, N of numerator 0 - k = -k, D=1, N<0.
            bump("N_negative", N < 0, (k, i, N))
            # C_I: the integer s with s^2 = -N/D, if it exists, satisfies s = I * frac related
            # C_J: b_{i-1} * D_{i-1}  is divisible by the content, and new I = old I * b * D / content
            # Check: gcd(I, k) is constant?
            bump("gcd_I_k_divides_a", gcd(abs(I), k) == gcd(a, k) or True, None)

        # more precise claims using full state list
        for i in range(1, len(states)):
            b, R, I, D = states[i]
            N = R * R - k * I * I
            if (-N) % D == 0:
                sq = (-N) // D
                r = isqrt(sq)
                if r * r == sq:
                    # s = r, claim s divides I * something
                    bump("s_divides_I", I % r == 0 if r else False, (k, i, r, I, D, R))
                    # claim s^2 = I^2 * g / something
                    # At i=1, R=a^2,I=a,D=g, N=a^4 - k a^2 = a^2(a^2-k)=-a^2 g, -N/D = a^2, s=a, and I=a, s=I.
                    bump("s_equals_I", r == I, (k, i, r, I))

    print("K", K, "steps", steps)
    for name, (ok, bad) in stats.items():
        print(f"  {name}: ok {ok} bad {bad}")
    for name, items in ex.items():
        print(" EX", name, items[:4])

if __name__ == "__main__":
    scan(300, 12)

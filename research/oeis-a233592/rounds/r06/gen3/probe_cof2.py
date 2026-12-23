"""How often is the L=5 cofactor coprime to the numerator support?"""
import math

def stats(j, u, cap=40):
    s = j - 1
    lo = int(math.floor(j * math.sqrt(u))) + 1
    hi = 3 * s
    coprime = share = integral = seen = 0
    for b1 in range(lo, hi + 1):
        if b1 <= s or seen >= cap:
            break
        b2_max = s * (2 * b1 + 1) // (b1 - s)
        for b2 in range(b1, b2_max + 1):
            if seen >= cap:
                break
            delta = b1 * b2 - s * (b1 + b2)
            if delta <= 0:
                continue
            nb = s * b2 * (b1 + 1)
            if nb % delta:
                continue
            b3 = nb // delta
            if b3 < b2:
                continue
            Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
            if Nu * s != b1 * b2 * b3:
                continue
            ga = b1 * (b2 * b3 + b2 + b3)
            m = int(math.isqrt(j * j * u))
            den = Nu * Nu * m * m - u * ga * ga
            if den <= 0:
                continue
            num = 2 * u * ga * Nu * s
            g = math.gcd(abs(num), abs(den))
            cof = abs(den) // g
            seen += 1
            support = 2 * u * ga * Nu * s
            if math.gcd(cof, support) == 1:
                coprime += 1
            else:
                share += 1
                if support % cof == 0:
                    integral += 1
    return seen, coprime, share, integral

for j, u in ((8, 2), (20, 2), (20, 3), (50, 2), (50, 5), (101, 2), (101, 5)):
    print(j, u, stats(j, u, 25))

"""Cofactor of the L=5 integrality denominator."""
import math

def cofactor(j, u, b1, b2, b3):
    s = j - 1
    Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
    ga = b1 * (b2 * b3 + b2 + b3)
    m = int(math.isqrt(j * j * u))
    den = Nu * Nu * m * m - u * ga * ga
    num = 2 * u * ga * Nu * s
    g = math.gcd(num, den)
    cof = den // g
    # does cof divide ga*Nu*s? (the variable part of num, ignoring 2u)
    return cof, cof.bit_length(), math.gcd(cof, ga * Nu * s * 2 * u)

# samples from earlier probe
samples = [
    (20, 2, 29, 57, 1710),
    (50, 2, 71, 161, 9016),
    (15, 2, 22, 42, 483),
    (5, 2, 8, 9, 81),
]
for j, u, b1, b2, b3 in samples:
    cof, bits, g2 = cofactor(j, u, b1, b2, b3)
    print(j, u, "cofactor", cof, "bits", bits, "gcd with num-support", g2, "blocked", cof != g2 or cof == 1)

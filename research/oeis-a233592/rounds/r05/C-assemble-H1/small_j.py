from enum_j import f1_prefixes, f2_prefixes, test_prefix
from math import isqrt

for j in range(2, 8):
    p1 = f1_prefixes(j)
    print("j", j, "f1", p1)
    for b1, b2, b3 in p1:
        for u in (2, 3, 5, 6, 7):
            if j * j * u >= b1 * b1:
                continue
            p = b1 * b2 * b3
            Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
            al4 = p + Nu
            ga4 = b1 * (b2 * b3 + b2 + b3)
            z = j - 1
            m = isqrt(j * j * u)
            den = p * p * m * m - u * ga4 * ga4 * z * z
            print("  u", u, "m", m, "den", den, "b", (b1, b2, b3))
print("f2 small", [(j, f2_prefixes(j)) for j in range(3, 41) if f2_prefixes(j)])

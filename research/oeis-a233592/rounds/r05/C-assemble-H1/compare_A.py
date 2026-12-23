# Is the forced A always strictly less than al4 when the denominator is positive?
from math import isqrt, gcd

below = 0
above = 0
equal = 0
examples_above = []
for b1 in range(1, 80):
    for b2 in range(b1, 80):
        for b3 in range(b2, 80):
            p = b1 * b2 * b3
            Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
            al4 = p + Nu
            ga4 = b1 * (b2 * b3 + b2 + b3)
            g = gcd(p, Nu)
            p1 = p // g
            N1 = Nu // g
            R = p1 + N1
            for u in (2, 3, 5, 6, 7):
                t0 = 1
                while t0 * t0 * N1 * N1 * u < 9:
                    j = t0 * (p1 + N1)
                    z = t0 * p1
                    if j * j * u >= b1 * b1:
                        t0 += 1
                        continue
                    m = isqrt(j * j * u)
                    den = p * p * m * m - u * ga4 * ga4 * z * z
                    num = 2 * u * ga4 * p * z * z
                    if den <= 0:
                        t0 += 1
                        continue
                    # compare num/den with al4: num ? al4*den
                    if num < al4 * den:
                        below += 1
                    elif num > al4 * den:
                        above += 1
                        if len(examples_above) < 10:
                            examples_above.append((u, b1, b2, b3, j, z, num, den, al4))
                    else:
                        equal += 1
                    t0 += 1

print("A<al4", below, "A>al4", above, "A=al4", equal)
for e in examples_above:
    print(e)

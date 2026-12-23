# Margin of d versus the E>0 threshold u*j^2*Q/al4^3, on den>0 candidates.
from math import isqrt, gcd

def stats(B):
    margins = []
    for b1 in range(1, B + 1):
        for b2 in range(b1, B + 1):
            for b3 in range(b2, B + 1):
                p = b1 * b2 * b3
                Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
                al4 = p + Nu
                ga4 = b1 * (b2 * b3 + b2 + b3)
                g = gcd(p, Nu)
                p1 = p // g
                N1 = Nu // g
                # Q = al4*(al4^2 - ga4^2) - 2*p*ga4
                diff = al4 * al4 - ga4 * ga4
                Q = al4 * diff - 2 * p * ga4
                for u in (2, 3, 5, 6, 7):
                    t0 = 1
                    while t0 * t0 * N1 * N1 * u < 9:
                        j = t0 * (p1 + N1)
                        z = t0 * p1
                        if j * j * u >= b1 * b1:
                            t0 += 1
                            continue
                        m = isqrt(j * j * u)
                        d = j * j * u - m * m
                        den = p * p * m * m - u * ga4 * ga4 * z * z
                        if den <= 0:
                            t0 += 1
                            continue
                        # threshold
                        # d ? u*j*j*Q / al4**3
                        # compare d * al4**3 ? u*j*j*Q
                        left = d * al4 * al4 * al4
                        right = u * j * j * Q
                        margins.append((right // left if left else None, u, b1, b2, b3, j, d, right > left))
                        t0 += 1
    ok = sum(1 for m in margins if m[-1])
    print("B", B, "den>0", len(margins), "E>0", ok)
    # smallest ratios right/left
    ratios = sorted((m[0], m[1:7]) for m in margins)
    print("smallest integer ratios", ratios[:8])

stats(40)

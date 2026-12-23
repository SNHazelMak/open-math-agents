"""At primes p|(j-1), compare v_p(num) and v_p(den) on L=5 fibres."""
import math

def v(n, p):
    n = abs(n)
    e = 0
    while n and n % p == 0:
        n //= p
        e += 1
    return e

def check(j, u, limit=30):
    s = j - 1
    lo = int(math.floor(j * math.sqrt(u))) + 1
    hi = min(3 * s, lo + 80)
    ps = []
    m = s
    p = 2
    while p * p <= m:
        if m % p == 0:
            ps.append(p)
            while m % p == 0:
                m //= p
        p += 1 if p == 2 else 2
    if m > 1:
        ps.append(m)
    bad_for_lemma = []  # cases where v_den <= v_num for all p|s, so division not blocked by s
    seen = 0
    for b1 in range(lo, hi + 1):
        if b1 <= s:
            continue
        b2_max = s * (2 * b1 + 1) // (b1 - s)
        for b2 in range(b1, min(b2_max, b1 + 40) + 1):
            delta = b1 * b2 - s * (b1 + b2)
            if delta <= 0:
                continue
            num_b3 = s * b2 * (b1 + 1)
            if num_b3 % delta != 0:
                continue
            b3 = num_b3 // delta
            if b3 < b2:
                continue
            Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
            if Nu * s != b1 * b2 * b3:
                continue
            ga = b1 * (b2 * b3 + b2 + b3)
            m0 = int(math.isqrt(j * j * u))
            den = Nu * Nu * m0 * m0 - u * ga * ga
            num = 2 * u * ga * Nu * s
            if den <= 0:
                continue
            seen += 1
            blocked = False
            for p in ps:
                if v(den, p) > v(num, p):
                    blocked = True
                    break
            if not blocked:
                bad_for_lemma.append((b1, b2, b3, num, den, ps))
            if seen >= limit and bad_for_lemma:
                return seen, bad_for_lemma
    return seen, bad_for_lemma

for j, u in ((20, 2), (50, 2), (101, 2), (101, 3), (15, 2)):
    seen, bad = check(j, u)
    print(f"j={j} u={u} seen={seen} unblocked={len(bad)}")
    if bad:
        print("  ex", bad[0][:5])

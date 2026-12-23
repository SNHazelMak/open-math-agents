"""Closed-form depth 3: any odd integer trace-zero q?"""
hits = []
for t in range(1, 2000):
    t2 = t * t
    for U in range(1, t + 1):
        num = 2 * t2 * (U + 1)
        den = 2 * U * (t + 1) + t
        if num % den == 0:
            q = num // den
            if q > t and q % 2 == 1:
                hits.append((t, U, q))
                if len(hits) >= 5:
                    break
    if len(hits) >= 5:
        break
print("depth3 odd integer hits", len(hits), hits[:5])

# count even integer q just to see the formula produces integers
even = 0
for t in range(1, 200):
    t2 = t * t
    for U in range(1, t + 1):
        num = 2 * t2 * (U + 1)
        den = 2 * U * (t + 1) + t
        if num % den == 0:
            q = num // den
            if q > t and q % 2 == 0:
                even += 1
print("depth3 even integer q with t<200", even)

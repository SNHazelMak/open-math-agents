"""Scan small L=4 words, ordered and not, for non-integral eta and (ii)-divisibility."""
import sympy
from math import gcd
from fractions import Fraction as F

def T_of(prefix):
    al, be, ga, de = 1, 1, 1, 0
    for x in prefix:
        al, be, ga, de = al * x + be, al * x, ga * x + de, ga * x
    return al, be, ga, de

def sqpart(n):
    c = 1
    for p, e in sympy.factorint(n).items():
        c *= p ** (e // 2)
    return c

def lastdigits(prefix, ordered_last=False):
    al, be, ga, de = T_of(prefix)
    E = al * de + be * ga
    H = 2 * al * ga
    G0 = 2 * be * de
    if E <= 0 or G0 <= 0:
        return []
    out = []
    bound = prefix[-1] if ordered_last else 1
    for W in sympy.divisors(H * G0 * G0):
        if W <= G0 or (W - G0) % E:
            continue
        b = (W - G0) // E
        if b < bound:
            continue
        if (H * b * b) % W:
            continue
        q = H * b * b // W
        if q <= b:
            continue
        out.append((b, q))
    return out

def analyze(prefix, b, q):
    al, be, ga, de = T_of(prefix)
    P = 1
    for x in prefix:
        P *= x
    E = al * de + be * ga
    th = F(2 * be * de, b)
    Y = th / P
    X = (E - q * th) / P
    # trace
    tr = 2 * X + q * Y
    c = sqpart(q * (q + 4))
    K = ga * b + 2 * de
    a0 = q * K // gcd(q * K, al * b * c)
    return Y, X, tr, a0, c

# ordered small box already known to be units. Search unordered prefixes digits 1..8, last free.
nonunits = []
units = 0
checked = 0
for s in range(1, 9):
    for m in range(1, 9):
        for r in range(1, 9):
            if s <= m <= r:
                continue  # skip ordered; we know those
            prefix = [s, m, r]
            for b, q in lastdigits(prefix, ordered_last=False):
                checked += 1
                Y, X, tr, a0, c = analyze(prefix, b, q)
                if Y.denominator == 1 and X.denominator == 1:
                    units += 1
                    continue
                nonunits.append((prefix + [b], q, str(Y), str(tr), a0, prefix[0], a0 <= prefix[0]))

print("checked", checked, "units", units, "nonunits", len(nonunits))
hits = [row for row in nonunits if row[-1]]
print("(ii)-divisibility hits among nonunits", len(hits))
for row in hits[:20]:
    print(" HIT", row)
print("sample nonunits:")
for row in nonunits[:12]:
    print(" ", row)

"""Check the printed Gaussian-integer witness without any floating-point search."""

from fractions import Fraction
from itertools import product


a = (-3383, -1595, 1956, -105, -565, -590, 694, 1615, -376, 645, -86, 708,
     1486, 649, -775, 796, -1314, 1627, -900, 513, -254, -2047, 3229, 1304, 703)
b = (-237, 1068, -3710, -358, -1909, 1098, -1476, -2205, -712, 756, -323,
     -1944, 1116, -1611, 128, -2874, 1847, -56, -346, 1798, -139, -447, 246, 217, 125)
points = list(product(range(5), repeat=2))
reps = [d for d in points if d <= tuple(-k % 5 for k in d)]
assert len(reps) == 13
weights = [1] + [2] * 12
norm_sq = sum(x*x + y*y for x, y in zip(a, b))


def column(d):
    for s, t in points:
        x = 5*((s + d[0]) % 5) + (t + d[1]) % 5
        y = 5*((s - d[0]) % 5) + (t - d[1]) % 5
        yield a[x]*a[y] - b[x]*b[y], a[x]*b[y] + b[x]*a[y]


cols = [list(column(d)) for d in reps]
# R[d,e] + i I[d,e] = sum_s xi(s,d) conjugate(xi(s,e)).
R = [[sum(x*u + y*v for (x, y), (u, v) in zip(c, d)) for d in cols] for c in cols]
I = [[sum(y*u - x*v for (x, y), (u, v) in zip(c, d)) for d in cols] for c in cols]
assert sum(w*R[j][j] for j, w in enumerate(weights)) == norm_sq**2
assert all(R[i][j] == R[j][i] and I[i][j] == -I[j][i]
           for i, j in product(range(13), repeat=2))


def first_nonpositive_minor(theta):
    p, q = theta.numerator, theta.denominator
    real = [[2*q*R[i][j] - ((2//weights[i])*p*norm_sq**2 if i == j else 0)
             for j in range(13)] for i in range(13)]
    imag = [[2*q*y for y in row] for row in I]
    mat = [r + [-y for y in u] for r, u in zip(real, imag)]
    mat += [u + r for r, u in zip(real, imag)]
    prev = 1
    # Bareiss pivots are the leading principal determinants.
    for k in range(26):
        pivot = mat[k][k]
        if pivot <= 0:
            return k + 1, ("zero" if pivot == 0 else "negative")
        for i in range(k + 1, 26):
            for j in range(k + 1, 26):
                numerator = pivot*mat[i][j] - mat[i][k]*mat[k][j]
                mat[i][j], remainder = divmod(numerator, prev)
                assert remainder == 0
        prev = pivot
    return None


for lower in (Fraction(1, 25), Fraction(1, 20)):
    assert first_nonpositive_minor(lower) is None
    print(f"lambda_min > {lower}: 26 positive leading minors")
lo, hi = 50000, 52000
while hi - lo > 1:
    mid = (lo + hi) // 2
    if first_nonpositive_minor(Fraction(mid, 10**6)) is None:
        lo = mid
    else:
        hi = mid
assert first_nonpositive_minor(Fraction(lo, 10**6)) is None
result = first_nonpositive_minor(Fraction(hi, 10**6))
assert result is not None and result[1] == "negative"
print(f"{lo}/1000000 < lambda_min < {hi}/1000000; negative leading minor of order {result[0]} at upper endpoint")
assert I[0][1] != 0
print(f"Im(unweighted integer relative-port entry 0,1) = {I[0][1]}")
purity = Fraction(sum(weights[i]*weights[j]*(R[i][j]**2 + I[i][j]**2)
                      for i, j in product(range(13), repeat=2)), norm_sq**4)
assert Fraction(904, 10000) < purity < Fraction(906, 10000)
print(f"trace = 1; P = {purity}; 904/10000 < P < 906/10000")

"""Aletheia c11-global-gap, draft 2: exact checks (all asserted) + one labelled float sanity part.

Part A (exact, Z[omega]): Alltop relative-port matrix 625*B(d,e) = 25*[e = +-d].
Part B (exact, integers): FROZEN Gaussian-integer witness psi* = (a + i b)/10^4 (no optimizer).
        lambda_min(B_even(psi*/|psi*|)) > 1/25 and > 1/20, enclosure 51459e-6 < lambda_min < 51460e-6,
        exact trace 1 and exact purity.  B_even = W^{1/2} conj(G) W^{1/2} / n^2, G the column Gram matrix.
Part D (exact rationals): the numeric constants used in Theorems 2.3 and 6.3 of draft_2.md.
Part E (FLOAT sanity only, not used in proofs): F_z(c) = 0 (reduced twisted-convolution identity).

Run: py analysis\\aletheia_c11-global-gap_certify2.py   (single-threaded; well under a minute)
"""
from fractions import Fraction as Fr
from itertools import product
import cmath, random

D = 5
pts = list(product(range(D), repeat=2))
idx = lambda p: 5 * (p[0] % 5) + (p[1] % 5)
add = lambda x, y: ((x[0] + y[0]) % D, (x[1] + y[1]) % D)
neg = lambda x: ((-x[0]) % D, (-x[1]) % D)
reps = [d for d in pts if d <= neg(d)]
assert len(reps) == 13 and reps[0] == (0, 0)
weights = [1] + [2] * 12


# ------------------------------------------------------------------ Part A
def E(p):
    a, b = p
    return (2 * (a ** 3 + 6 * a * b * b)) % D     # psi(a,b) = omega^{E}/5 (engine.core.alltop_f25)


for d in pts:
    for e in pts:
        cnt = [0] * 5
        for s in pts:
            cnt[(E(add(s, d)) + E(add(s, neg(d))) - E(add(s, e)) - E(add(s, neg(e)))) % D] += 1
        target = 25 if e in (d, neg(d)) else 0
        v = [cnt[0] - target] + cnt[1:]
        assert len(set(v)) == 1          # sum n_k omega^k = m  iff (n_0-m, n_1..n_4) constant
print("Part A: 625*B(d,e) = 25*[e=+-d] for all 625 pairs: PASSED")
assert Fr(1, 625) + 12 * Fr(4, 625) == Fr(49, 625)
print("Part A: B_even = diag(1/25, (2/25)^12), P(Alltop) = 49/625: PASSED")

# ------------------------------------------------------------------ Part B (frozen witness)
a = (-3383, -1595, 1956, -105, -565, -590, 694, 1615, -376, 645, -86, 708,
     1486, 649, -775, 796, -1314, 1627, -900, 513, -254, -2047, 3229, 1304, 703)
b = (-237, 1068, -3710, -358, -1909, 1098, -1476, -2205, -712, 756, -323,
     -1944, 1116, -1611, 128, -2874, 1847, -56, -346, 1798, -139, -447, 246, 217, 125)
n2 = sum(x * x + y * y for x, y in zip(a, b))       # |10^4 psi*|^2


def column(d):
    out = []
    for s in pts:
        x, y = idx(add(s, d)), idx(add(s, neg(d)))
        out.append((a[x] * a[y] - b[x] * b[y], a[x] * b[y] + b[x] * a[y]))
    return out


cols = [column(d) for d in reps]
# Rel + i Img = sum_s xi(s,d) conj(xi(s,e)) = conj(G[d,e]),  G[d,e] = sum_s conj(xi(s,d)) xi(s,e)
Rel = [[sum(x * u + y * v for (x, y), (u, v) in zip(c, dd)) for dd in cols] for c in cols]
Img = [[sum(y * u - x * v for (x, y), (u, v) in zip(c, dd)) for dd in cols] for c in cols]
assert all(Rel[i][j] == Rel[j][i] and Img[i][j] == -Img[j][i] for i, j in product(range(13), repeat=2))
assert sum(w * Rel[j][j] for j, w in enumerate(weights)) == n2 ** 2      # trace B_even = 1 exactly
print("Part B: exact tr B_even(psi*/|psi*|) = 1: PASSED")
assert Img[0][1] != 0
print("Part B: Im of relative-port entry (0,1) is nonzero (", Img[0][1], ") -> conj(G) matters, spectrum not")


def first_nonpositive_minor(theta):
    """Bareiss on the integer real embedding of 2q*(n2^2 B_even-type matrix) - ... ; None iff PD."""
    p, q = theta.numerator, theta.denominator
    re_ = [[2 * q * Rel[i][j] - ((2 // weights[i]) * p * n2 ** 2 if i == j else 0) for j in range(13)]
           for i in range(13)]
    im_ = [[2 * q * y for y in row] for row in Img]
    mat = [r + [-y for y in u] for r, u in zip(re_, im_)] + [u + r for r, u in zip(re_, im_)]
    prev = 1
    for k in range(26):
        piv = mat[k][k]
        if piv <= 0:
            return k + 1, piv
        for i in range(k + 1, 26):
            for j in range(k + 1, 26):
                num = piv * mat[i][j] - mat[i][k] * mat[k][j]
                mat[i][j], r = divmod(num, prev)
                assert r == 0
        prev = piv
    return None


# W^{-1/2}(B_even - theta I)W^{-1/2} * n2^2 = conj(G) - theta n2^2 W^{-1}; times 2q gives the integer matrix.
for th in (Fr(1, 25), Fr(1, 20), Fr(51459, 10 ** 6)):
    assert first_nonpositive_minor(th) is None
    print(f"Part B: lambda_min(B_even(psi*)) > {th}: all 26 leading minors positive: PASSED")
res = first_nonpositive_minor(Fr(51460, 10 ** 6))
assert res is not None and res[1] < 0
print(f"Part B: lambda_min < 51460/10^6 (negative leading minor of order {res[0]}): PASSED")
P = Fr(sum(weights[i] * weights[j] * (Rel[i][j] ** 2 + Img[i][j] ** 2)
           for i, j in product(range(13), repeat=2)), n2 ** 4)
assert Fr(904, 10000) < P < Fr(906, 10000)
print("Part B: exact P(psi*/|psi*|) in (0.0904, 0.0906): PASSED")

# ------------------------------------------------------------------ Part D (constants)
g = lambda s: (13 * s * s - 2 * s + 1) / 12
assert g(Fr(1, 25)) == Fr(49, 625) and g(Fr(37, 325)) == Fr(49, 625)
assert g(Fr(2, 25)) == Fr(1, 13) + Fr(1, 97500)
print("Part D: g(1/25) = g(37/325) = 49/625, g(2/25) = 1/13 + 1/97500: PASSED")
# sqrt(624) < 2498/100 and sqrt(26) < 50991/10000 (squares compared exactly)
assert Fr(2498, 100) ** 2 > 624 and Fr(50991, 10000) ** 2 > 26
K = 26 * (2 * Fr(2498, 100) + 23 * Fr(50991, 10000))      # > 26*sqrt(26)*(2 sqrt 24 + 23)
assert K < 4349
print("Part D: 26*sqrt26*(2*sqrt24+23) <", float(K), "< 4349: PASSED")
assert 623 + 23 * Fr(50991, 10000) < 741
print("Part D: 623 + 23*sqrt26 < 741: PASSED")
assert Fr(26 * 26 - 26, 26) == 25                             # sanity
assert 624 * Fr(1, 26) == 24
print("Part D: 624*(1/26) = 24 = sum_{z!=0} q(z): PASSED")

# ------------------------------------------------------------------ Part E (float sanity only)
random.seed(1)
psi = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(25)]
nn = sum(abs(z) ** 2 for z in psi) ** 0.5
psi = [z / nn for z in psi]
w5 = cmath.exp(2j * cmath.pi / 5)


def c(u, v):
    return sum((psi[idx(add(x, u))]).conjugate() * w5 ** ((v[0] * x[0] + v[1] * x[1]) % 5) * psi[idx(x)]
               for x in pts)


C = {(u, v): c(u, v) for u in pts for v in pts}
assert abs(C[((0, 0), (0, 0))] - 1) < 1e-12
assert abs(sum(abs(t) ** 2 for t in C.values()) - 25) < 1e-10
zero = ((0, 0), (0, 0))
err = 0.0
for z in C:
    if z == zero:
        continue          # F_z is defined for z != 0 only
    az, bz = z
    tot = 0
    for w in C:
        if w in (zero, z):
            continue
        aw, bw = w
        zw = ((az[0] - aw[0]) % 5, (az[1] - aw[1]) % 5), ((bz[0] - bw[0]) % 5, (bz[1] - bw[1]) % 5)
        ph = w5 ** (-(bw[0] * zw[0][0] + bw[1] * zw[0][1]) % 5)
        tot += C[w] * C[zw] * ph
    err = max(err, abs(tot - 23 * C[z]))
print(f"Part E (float): max_z |F_z(c)| = {err:.2e}  (sum_z q = 25 checked)")
assert err < 1e-10
# Alltop overlaps: |c| in {0, 1/5}, nonzero phases in mu_10 (float sanity; illustrates Theorem 6.3's class)
psiA = [w5 ** E(p) / 5 for p in pts]
worst = 0.0
for u in pts:
    for v in pts:
        if (u, v) == zero:
            continue
        t = sum(psiA[idx(add(x, u))].conjugate() * w5 ** ((v[0] * x[0] + v[1] * x[1]) % 5) * psiA[idx(x)]
                for x in pts)
        if abs(t) > 1e-9:
            worst = max(worst, abs(abs(t) - 0.2), abs((t / abs(t)) ** 10 - 1))
print(f"Part E (float): Alltop nonzero overlaps have |c| = 1/5 and phase in mu_10 (max dev {worst:.1e})")
assert worst < 1e-9
print("ALL ASSERTIONS PASSED")



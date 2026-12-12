"""Audit the archived dyadic witnesses; certify using Weyl character sums."""

import contextlib
import io
import runpy
from collections import Counter
from itertools import product
from pathlib import Path

from flint import acb, arb, ctx, fmpq


def rat(text):
    return fmpq(text)


path = Path(__file__).with_name("aletheia_c15-cubic-bridge_certify.py")
with contextlib.redirect_stdout(io.StringIO()):
    seed = runpy.run_path(str(path))
ctx.prec = 240
ctx.threads = 1
Z = seed["Z"]
r = arb(26).rsqrt()
roots = [acb(arb(fmpq(2 * k, 5))).exp_pi_i() for k in range(5)]
zero = Z[0]
d = {zero: acb(1)}
for z, n in seed["theta_int"].items():
    d[z] = r * acb(0, arb(fmpq(n, 2**40))).exp()


def bracket(z, w):
    return z[2] * w[0] + z[3] * w[1] - z[0] * w[2] - z[1] * w[3]


# tr(D_-z D_-w D_-u) vanishes unless u=-z-w; then the last
# multiplication has trivial phase and only the z,w phase remains.
cubic = acb(0)
for z in Z:
    for w in Z:
        u = tuple((-z[j] - w[j]) % 5 for j in range(4))
        cubic += d[z] * d[w] * d[u] * roots[(3 * bracket(z, w)) % 5]
cubic = (cubic / 625).real
print("independent cubic:", cubic.str(45))
cubic_center = arb(rat("9621467481028847807686442/10000000000000000000000000"))
assert abs(cubic - cubic_center) < arb(rat("43/10000000000000000000000000000"))
assert cubic > arb(rat("96214674810288478/100000000000000000"))
printed_lo = arb(rat("96214674810288478077/100000000000000000000"))
assert cubic < printed_lo
print("cubic is strictly BELOW the original certificate's printed strict lower bound")

# tr(D_u Pi)=1, hence tr(D_z^dag D_-2w Pi)=omega^[z,w].
parity = []
for w in Z:
    f = sum((d[z] * roots[bracket(z, w) % 5] for z in Z), acb(0)).real / 25
    assert -arb(rat("3568/10000")) < f < arb(rat("5156/10000"))
    parity.append(f)
print("all 625 direct parity inequalities verified")
clusters, label = [], [None] * len(Z)
for i in sorted(range(len(Z)), key=lambda i: float(parity[i].mid())):
    if not clusters or float((parity[i] - parity[clusters[-1][0]]).mid()) > 1e-6:
        clusters.append([])
    label[i] = len(clusters) - 1
    clusters[-1].append(i)
for c, e in zip(clusters, clusters[1:]):
    assert max(parity[i].upper() for i in c) < min(parity[j].lower() for j in e)
print("floating parity cluster counts (size: multiplicity):",
      sorted(Counter(map(len, clusters)).items()))

# Any exact parity-preserving affine (anti)symplectic map fixes the
# unique singleton and must preserve every interval-separated cluster.
[center] = [Z[c[0]] for c in clusters if len(c) == 1]
index = {z: i for i, z in enumerate(Z)}
centered = [tuple((u - v) % 5 for u, v in zip(z, center)) for z in Z]
basis = [tuple(int(j == k) for j in range(4)) for k in range(4)]
translated_basis = [tuple((c + x) % 5 for c, x in zip(center, b)) for b in basis]
choices = [[centered[i] for i in clusters[label[index[w]]]] for w in translated_basis]
approximate, possible_exact = [], []
for cols in product(*choices):
    signs = [s for s in (-1, 1)
             if all((bracket(cols[i], cols[j]) - s * bracket(basis[i], basis[j])) % 5 == 0
                    for i in range(4) for j in range(i))]
    if not signs:
        continue
    [sign] = signs
    perm = [index[tuple((center[k] + sum(col[k] * xj for col, xj in zip(cols, x))) % 5
                        for k in range(4))] for x in centered]
    if any(label[i] != label[j] for i, j in enumerate(perm)):
        continue
    # Nondegeneracy of the preserved bracket implies this map is bijective.
    power, order = list(perm), 1
    while any(i != j for i, j in enumerate(power)):
        power = [perm[j] for j in power]
        order += 1
    approximate.append((sign, order))
    if all((parity[i] - parity[j]).contains(0) for i, j in enumerate(perm)):
        possible_exact.append((sign, order))
print("cluster-preserving affine maps (bracket multiplier, order):", sorted(approximate))
assert possible_exact == [(1, 1)]
print("only identity can preserve all parity values of the exact dyadic witness")

# Analytic derivative in one representative phase at the exact witness.
z = Z[1]
assert z < tuple(-j % 5 for j in z)
s = acb(0)
for a in Z:
    b = tuple((-z[j] - a[j]) % 5 for j in range(4))
    s += d[a] * d[b] * roots[(3 * bracket(a, b)) % 5]
grad = -(arb(6) / 625) * (d[z] * s).imag
assert not grad.contains(0)
print(f"dyadic witness phase derivative at {z} (nonstationary):", grad.str(25))

phi = seed["phi"]
norm2 = sum((v.real**2 + v.imag**2 for v in phi.values()), arb(0))
l1, fourth = arb(0), arb(0)
for a, b, c, e in Z[1:]:
    buckets = [acb(0) for _ in roots]
    for (x, y), v in phi.items():
        k = (3 * (a * c + b * e) + c * x + e * y) % 5
        buckets[k] += phi[((x + a) % 5, (y + b) % 5)].conjugate() * v
    mag = abs(sum((v * w for v, w in zip(buckets, roots)), acb(0))) / norm2
    l1 += mag
    fourth += mag**4
assert l1.overlaps(seed["L1"])
purity = (1 + fourth) / 25
assert purity.overlaps(seed["Pphi"])
assert arb(rat("7976017273/100000000000")) < purity < arb(rat("7976017274/100000000000"))
l1_center = rat("1206142793461521741546664/10000000000000000000000")
l1_offset = l1 - arb(l1_center)
print("L1 minus draft center:", l1_offset.str(25))
assert l1_offset > arb(rat("29/10000000000000000000000000"))
assert abs(l1_offset) < arb(rat("3/1000000000000000000000000"))
assert l1 > arb(rat("120614/1000"))
assert seed["num"].real / seed["den"] > arb(rat("98609629846/100000000000"))
assert (1 + l1 * r) / 25 > arb(rat("98617625231/100000000000"))

one13 = fmpq(1, 13)
delta_cap = 1 - rat("96214674810288478/100000000000000000")
eta_cap = rat("151399860704254/1000000000000000")
assert fmpq(3, 2) * eta_cap**2 + eta_cap**3 > delta_cap
assert one13 + eta_cap**2 / 26 < rat("778046891470/10000000000000")
assert one13 + delta_cap / 91 < rat("773390468/10000000000")
assert one13 + delta_cap**2 / 234 < rat("769292003/10000000000")
assert (1 + arb(24**3) / l1**2) / 25 < arb(rat("780098595/10000000000"))
print("all quoted decimal caps verified using rational comparisons and balls")

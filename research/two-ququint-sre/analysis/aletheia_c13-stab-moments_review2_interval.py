"""Independent interval audit of draft 2's fixed dyadic witness."""

import json
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
from time import process_time

from mpmath import iv, mp


iv.prec = mp.prec = 145
F = tuple(product(range(5), repeat=4))
ZERO = F[0]


def q(value):
    x = Fraction(value)
    return iv.mpf(x.numerator) / x.denominator


def sc(a, z):
    return tuple(a * x % 5 for x in z)


def sp(z, w):
    return (z[2] * w[0] + z[3] * w[1] - z[0] * w[2] - z[1] * w[3]) % 5


def geometry():
    planes = []
    for p, h in combinations(range(4), 2):
        slots = [(i, j) for i, pivot in enumerate((p, h))
                 for j in range(pivot + 1, 4) if j not in (p, h)]
        for entries in product(range(5), repeat=len(slots)):
            m = [[0] * 4 for _ in range(2)]
            m[0][p] = m[1][h] = 1
            for (i, j), v in zip(slots, entries):
                m[i][j] = v
            x, y = m
            if sp(x, y) == 0:
                planes.append(tuple((tuple((a * s + b * t) % 5
                                           for s, t in zip(x, y)), a, b)
                                    for a, b in product(range(5), repeat=2)
                                    if a or b))
    assert len(planes) == 156
    assert len({frozenset(z for z, _, _ in p) for p in planes}) == 156
    assert all(sum(z in {w for w, _, _ in p} for p in planes) == 6 for z in F[1:])
    return planes


def phase_data():
    path = Path(__file__).with_name("aletheia_c13-stab-moments_linecons_data.json")
    data = json.loads(path.read_text())
    lines = [tuple(z) for z in data["lines"]]
    arrays = [data["theta0_num_over_2^40"], data["u1_num_over_2^20"], data["u2_num_over_2^20"]]
    assert len(lines) == 156 and all(len(a) == 312 for a in arrays)
    out = {}
    for j, z in enumerate(lines):
        for k, sign, off in ((1, 1, 0), (4, -1, 0), (2, 1, 156), (3, -1, 156)):
            i = off + j
            out[sc(k, z)] = (q(Fraction(sign * arrays[0][i], 2**40)),
                             q(Fraction(sign * arrays[1][i], 2**20)),
                             q(Fraction(sign * arrays[2][i], 2**20)),
                             q(sign * (i == 0)), q(sign * (i == 1)))
    assert set(out) == set(F[1:])
    return out


def evaluate(planes, data, box):
    angle = {z: a + b * box[0] + c * box[1] for z, (a, b, c, _, _) in data.items()}
    r = 1 / iv.sqrt(26)
    cis = [iv.exp(iv.j * (2 * iv.pi * k / 5)) for k in range(5)]
    d = {z: r * iv.exp(iv.j * arg) for z, arg in angle.items()}
    prob, m3, m4 = [], q(0), q(0)
    j3, j4 = [q(0)] * 4, [q(0)] * 4
    for p in planes:
        for k, l in product(range(5), repeat=2):
            terms = [(cis[(k * a + l * b) % 5] * d[z], data[z][1:]) for z, a, b in p]
            v = (1 + sum(x.real for x, _ in terms)) / 25
            der = [-sum(x.imag * u[i] for x, u in terms) / 25 for i in range(4)]
            prob.append(v)
            m3 += v**3
            m4 += v**4
            for i in range(4):
                j3[i] += 3 * v**2 * der[i]
                j4[i] += 4 * v**3 * der[i]
    vals, jvals = [], []
    for h, k in ((2, 3), (3, 2)):
        terms = [(d[z]**h * d[sc(k, z)], data[z][1:], data[sc(k, z)][1:]) for z in data]
        vals.append((1 + sum(x.real for x, _, _ in terms)) / 25)
        jvals.append([-sum(x.imag * (h * u[i] + v[i]) for x, u, v in terms) / 25
                      for i in range(4)])
    m, y = vals
    residual = (m3 - q("6/5") * (1 + m),
                m4 - (24 + 96 * m + 96 * y + q("96/13")) / 250)
    jm, jy = jvals
    jac = [[j3[i] - q("6/5") * jm[i] for i in range(4)],
           [j4[i] - q("96/250") * (jm[i] + jy[i]) for i in range(4)], jm, jy]
    return residual, jac, prob, {ZERO: q(1) + 0 * iv.j, **d}, cis


def determinant(a):
    n = len(a)
    return sum((-1)**sum(p[i] > p[j] for i, j in combinations(range(n), 2))
               * prod(a[i][p[i]] for i in range(n)) for p in permutations(range(n)))


def prod(items):
    acc = 1
    for v in items:
        acc *= v
    return acc


def main():
    start = process_time()
    planes, data = geometry(), phase_data()
    c = tuple(Fraction(s) for s in ("1.3146874641042630759e-6", "-5.0901635576529570627e-6"))
    # Widen the reported box to cover rounding of the displayed centre.
    rad = Fraction(1, 2**69)
    box = [iv.mpf([q(x - rad).a, q(x + rad).b]) for x in c]
    f0, j0, *_ = evaluate(planes, data, [q(x) for x in c])
    _, jac, p, d, cis = evaluate(planes, data, box)
    approx = mp.matrix([[mp.mpf(j0[i][j].mid) for j in range(2)] for i in range(2)])**-1
    y = [[Fraction(int(mp.nint(approx[i, j] * 2**60)), 2**60) for j in range(2)] for i in range(2)]
    assert determinant(y) != 0
    defect = [[int(i == j) - sum(q(y[i][k]) * jac[k][j] for k in range(2))
               for j in range(2)] for i in range(2)]
    for i in range(2):
        shift = -sum(q(y[i][k]) * f0[k] for k in range(2))
        norm = sum(abs(v) for v in defect[i])
        assert norm < q(Fraction(1, 10**19))
        assert abs(shift) + norm * q(rad) < q(rad)
    print("Contraction maps the exact box strictly inside itself; nonsingular preconditioner.")
    assert all(x > q("0.0007330453") for x in p)
    assert max(x.a for x in p) > q("0.2194")
    print("All 3900 probabilities > 0.0007330453; at least one is strictly > 0.2194.")
    full_det = determinant(jac)
    assert full_det > 0 or full_det < 0
    print("Jacobian of (E3,E4,M3,Y) in four phase directions is nonsingular:", full_det)
    # v_A = sum of cubes of the real finite Fourier transform, divided by 25.
    spectrum = d
    for i in range(4):
        spectrum = {z: sum(cis[(z[i] * j) % 5] * spectrum[z[:i] + (j,) + z[i + 1:]]
                           for j in range(5)) for z in F}
    assert all(x.imag.a <= 0 <= x.imag.b for x in spectrum.values())
    va = sum((x.real / 25)**3 for x in spectrum.values()) / 25
    assert va > 2
    print("Anti-identity expectation > 2 (incompatible with purity and R5):", va)
    print(f"CPU {process_time() - start:.1f} s")


if __name__ == "__main__":
    main()

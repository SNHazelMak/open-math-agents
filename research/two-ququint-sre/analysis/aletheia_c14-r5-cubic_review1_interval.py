"""Independent interval audit using RREF planes and the copy permutation itself."""

import json
from fractions import Fraction
from itertools import product
from pathlib import Path
from runpy import run_path
from time import process_time

from flint import acb, arb, ctx, fmpq
from sympy import Matrix

HERE = Path(__file__).parent
ctx.prec = 180
ctx.threads = 1
F = tuple(product(range(5), repeat=4))
ZERO = F[0]
V = tuple(product(range(5), repeat=2))
COPY = (1, 2, 0)
W = [acb(arb(2 * k) / 5).exp_pi_i() for k in range(5)]
R = arb(26).rsqrt()


def q(value):
    x = Fraction(value)
    return arb(fmpq(x.numerator, x.denominator))


def sc(k, z):
    return tuple(k * u % 5 for u in z)


def phase_table(arrays):
    lines = [z for z in F[1:] if z == min(sc(j, z) for j in range(1, 5))]
    assert len(lines) == 156 and all(len(a) == 312 for a in arrays)
    out = {ZERO: (arb(0),) * len(arrays)}
    for i, z in enumerate(lines):
        for j, sign, off in ((1, 1, 0), (4, -1, 0), (2, 1, 156), (3, -1, 156)):
            out[sc(j, z)] = tuple(q(Fraction(sign * a[off + i], 2**d))
                                  for a, d in zip(arrays, (40, 20, 20, 20)))
    assert set(out) == set(F)
    return out


def char_data(table, par):
    d = {z: R * acb(0, row[0] + sum(u * x for u, x in zip(row[1:], par))).exp()
         for z, row in table.items() if z != ZERO}
    return {ZERO: acb(1), **d}


def rho_entries(d):
    rho = {}
    for x, y in product(V, repeat=2):
        a = tuple((v - u) % 5 for u, v in zip(x, y))
        rho[x, y] = sum(d[a + b] * W[-sum(v * (3 * u + t) for u, v, t in zip(a, b, x)) % 5]
                        for b in V) / 25
    return rho


def orbit_sum(rho, mats, perm):
    val, der = acb(0), [acb(0)] * len(mats)
    for x in product(V, repeat=3):
        s = tuple(4 * sum(y[j] for y in x) for j in range(2))
        y = tuple(tuple((s[j] - x[i][j]) % 5 for j in range(2)) for i in perm)
        ij = tuple(zip(x, y))
        a, b, c = [rho[key] for key in ij]
        val += a * b * c
        for k, m in enumerate(mats):
            der[k] += m[ij[0]] * b * c + a * m[ij[1]] * c + a * b * m[ij[2]]
    return val.real, [v.real for v in der]


def evaluate(table, planes, par):
    d = char_data(table, par)
    dj = [{z: acb(0, table[z][i + 1]) * d[z] for z in F} for i in range(3)]
    ps, pd = [], []
    for plane in planes:
        for k, l in V:
            terms = [(z, W[(k * a + l * b) % 5]) for z, a, b in plane]
            ps.append((1 + sum((d[z] * w).real for z, w in terms)) / 25)
            pd.append([sum((m[z] * w).real for z, w in terms) / 25 for m in dj])
    moments, md = [], []
    for power, j in ((2, 3), (3, 2)):
        terms = [(z, sc(j, z), (d[z]**power * d[sc(j, z)]).real,
                  (d[z]**power * d[sc(j, z)]).imag) for z in F]
        moments.append(sum(v for _, _, v, _ in terms) / 25)
        md.append([-sum(v * (power * table[z][i + 1] + table[w][i + 1])
                        for z, w, _, v in terms) / 25 for i in range(3)])
    m, y = moments
    jm, jy = md
    rho = rho_entries(d)
    vac, dac = orbit_sum(rho, [rho_entries(u) for u in dj], COPY)
    f = [sum(p**3 for p in ps) - q("6/5") * (1 + m),
         sum(p**4 for p in ps) - (24 + 96 * m + 96 * y + q("96/13")) / 250,
         vac - m]
    jac = [[3 * sum(p**2 * row[i] for p, row in zip(ps, pd)) - q("6/5") * jm[i] for i in range(3)],
           [4 * sum(p**3 * row[i] for p, row in zip(ps, pd)) - q("96/250") * (jm[i] + jy[i])
            for i in range(3)],
           [dac[i] - jm[i] for i in range(3)]]
    va, _ = orbit_sum(rho, [], (0, 1, 2))
    tr3 = sum(rho[x, y] * rho[y, z] * rho[z, x] for x, y, z in product(V, repeat=3)).real
    return f, jac, ps, va, tr3, m, vac, sum(v.real for v in d.values()) / 25


def box(center, rad):
    return [q(c) + arb(0, q(rad)) for c in center]


def main():
    start = process_time()
    c13_name = "aletheia_c13-stab-moments_"
    geometry = run_path(str(HERE / (c13_name + "review2_interval.py")))["geometry"]
    planes = geometry()
    data = json.loads((HERE / "aletheia_c14-r5-cubic_certify_data.json").read_text())
    table = phase_table([data["theta0_num_over_2^40"], *data["u_num_over_2^20"]])
    c = tuple(Fraction(s) for s in ("1.335895e-13", "1.907220e-13", "-1.406921e-13"))
    rad = Fraction(1, 2**60)
    f0, j0, *_ = evaluate(table, planes, [q(x) for x in c])
    _, jac, ps, va, tr3, m, vac, fzero = evaluate(table, planes, box(c, rad))
    # The approximate inverse selects a rational; only the subsequent Arb and rational tests certify it.
    approx = Matrix([[Fraction(float(v.mid())) for v in row] for row in j0]).inv()
    y = [[Fraction(round(Fraction(approx[i, j]) * 2**40), 2**40) for j in range(3)] for i in range(3)]
    assert Matrix(y).det() != 0
    for i in range(3):
        delta = -sum(q(y[i][k]) * f0[k] for k in range(3))
        norm = sum(abs(int(i == j) - sum(q(y[i][k]) * jac[k][j] for k in range(3)))
                   for j in range(3))
        assert norm < q("1e-12") and abs(delta) + norm * q(rad) < q(rad / 2)
    print("Contraction maps the exact box strictly inside its half-radius box; preconditioner is nonsingular.")
    assert all(p > q("0.0004676") for p in ps)
    assert q("1.8970890157") < va < q("1.8970890159") and not va.overlaps(q("1.8970890158"))
    assert q("0.1259873859") < tr3 < q("0.1259873861") and not tr3.overlaps(q("0.1259873860"))
    assert q("0.1490637877") < m < q("0.1490637879") and q("0.1490637877") < vac < q("0.1490637879")
    assert q("3.56") < fzero < q("3.57")
    print("Every stabilizer probability is > 0.0004676.")
    print("1.8970890157 < v_A < 1.8970890159, excluding the printed singleton:", va.str(24))
    print("0.1259873859 < tr(rho^3) < 0.1259873861, excluding the printed singleton:", tr3.str(24))
    print("0.1490637877 < M3, v_Ac < 0.1490637879:", m.str(24), vac.str(24))
    print("3.56 < f_W(0) < 3.57:", fzero.str(24))
    data = json.loads((HERE / (c13_name + "linecons_data.json")).read_text())
    assert [list(z) for z in F[1:] if z == min(sc(j, z) for j in range(1, 5))] == data["lines"]
    table = phase_table([data["theta0_num_over_2^40"], data["u1_num_over_2^20"], data["u2_num_over_2^20"]])
    c = tuple(Fraction(s) for s in ("1.3146874641042630759e-6", "-5.0901635576529570627e-6"))
    f13 = sum(v.real for v in char_data(table, box(c, Fraction(1, 2**69))).values()) / 25
    assert q("3.65") < f13 < q("3.66")
    print("3.65 < f_c13(0) < 3.66 on c13 review_2's independently verified root box:", f13.str(24))
    print(f"CPU {process_time() - start:.1f} s")


if __name__ == "__main__":
    main()

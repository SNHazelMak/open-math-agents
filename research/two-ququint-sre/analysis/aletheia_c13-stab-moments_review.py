"""Independent interval and exact-arithmetic checks for the c13 draft review."""

from fractions import Fraction
from itertools import product

from mpmath import iv


def rat(value):
    q = Fraction(value)
    return iv.mpf(q.numerator) / q.denominator


def dyadic(text, bits=160):
    q = Fraction(text) * 2**bits
    point = iv.mpf(q.numerator // q.denominator) / 2**bits
    assert point.a == point.b
    return point


def moment_check():
    iv.prec = 220
    mf = Fraction(955633463301359893638247, 15716035654990179271180288)
    yf = Fraction(313669660355436123624227, 7858017827495089635590144)
    a3 = (1 + mf) / 130
    a4 = (24 + Fraction(96, 13) + 96 * (mf + yf)) / 39000
    alpha = 26 * (25 * mf - 1) / 312
    omega = 26**2 * (25 * yf - 1) / 624
    assert -1 < omega < 1 and 26 * alpha**2 < (1 + omega) ** 2
    print("Pseudomoment target is in the open line-region (exact rational comparisons).")

    points = list(product(range(5), repeat=2))
    reps = [v for v in points if v < ((-v[0]) % 5, (-v[1]) % 5)]
    assert len(reps) == 12
    fixed = [
        6656196222031, -416307000140, 4565799542088, 5272357457907,
        -3505650669654, -2739078400394, -44526912495, -3096484173441,
        5335243283435, 1014888846108,
    ]
    fixed = [rat(Fraction(k, 10**12)) for k in fixed]
    r = 1 / iv.sqrt(26)
    tau = 2 * iv.pi

    def evaluate(coords):
        phases = coords + fixed
        ps, ds = [], []
        for x, y in points:
            arguments = [tau * ((x * u + y * v) % 5) / 5 - t for (u, v), t in zip(reps, phases)]
            ps.append((1 + 2 * r * sum(map(iv.cos, arguments))) / 25)
            ds.append([2 * r * iv.sin(argument) / 25 for argument in arguments[:2]])
        f = [sum(p**3 for p in ps) - rat(a3), sum(p**4 for p in ps) - rat(a4)]
        jac = [[sum(k * p**(k - 1) * d[j] for p, d in zip(ps, ds)) for j in range(2)] for k in (3, 4)]
        return f, jac, ps

    c = [dyadic("-2.5847371377820665846417900572"), dyadic("-1.42724936475876132684481017174")]
    rad = iv.mpf(1) / 2**80
    box = [iv.mpf([v - rad, v + rad]) for v in c]
    f0, j0, _ = evaluate(c)
    inv = iv.inverse(iv.matrix(j0))
    pre = [[inv[i, j].mid for j in range(2)] for i in range(2)]
    assert all(v.a == v.b for row in pre for v in row)
    det = pre[0][0] * pre[1][1] - pre[0][1] * pre[1][0]
    assert 0 not in det
    _, jac, ps = evaluate(box)
    ij = [[int(i == j) - sum(pre[i][k] * jac[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    assert all(sum(abs(v) for v in row).b < rat("1e-15").a for row in ij)
    kk = [c[i] - sum(pre[i][j] * f0[j] for j in range(2))
          + sum(ij[i][j] * (box[j] - c[j]) for j in range(2)) for i in range(2)]
    assert all(x.a < k.a and k.b < x.b for x, k in zip(box, kk))
    assert all(p.a > rat("0.0060011").b for p in ps)
    print("Fixed rational phases: strict Krawczyk inclusion, invertible preconditioner,")
    print("contraction norm < 10^-15, and all probabilities > 0.0060011 (interval).")

    angles = dict(zip(reps, box + fixed))
    angles.update({((-u) % 5, (-v) % 5): -a for (u, v), a in list(angles.items())})

    def scale(k, z):
        return tuple((k * a) % 5 for a in z)

    # Six planes contain each projective line. If 156 copies of this p were
    # overlap-consistent, the nonzero-frequency sums would count each z six times.
    line_m3 = (1 + 26 * 2 * r**3 * sum(iv.cos(2 * angles[z] + angles[scale(3, z)]) for z in reps)) / 25
    line_y = (1 + 26 * 2 * r**4 * sum(iv.cos(3 * angles[z] + angles[scale(2, z)]) for z in reps)) / 25
    for v, target, lo, hi in ((line_m3, mf, "0.00980", "0.00981"), (line_y, yf, "-0.00804", "-0.00803")):
        diff = v - rat(target)
        assert rat(lo).b < diff.a and diff.b < rat(hi).a and 0 not in diff
        print(f"Line-marginal target mismatch (inferred value - assigned target): {diff}")


def orbit_check():
    # k=(1,1,1,2) has norm 2, so its reflection is I-kk^T mod 5.
    k = (1, 1, 1, 2)
    o = [[(int(i == j) - ki * kj) % 5 for j, kj in enumerate(k)] for i, ki in enumerate(k)]
    po = [o[i] for i in (1, 2, 3, 0)]

    def fixed_count(matrix):
        return sum(all(sum(a * b for a, b in zip(row, x)) % 5 == x[i] for i, row in enumerate(matrix))
                   for x in product(range(5), repeat=4))

    assert fixed_count(o) == 125 and fixed_count(po) == 25
    print("Class-2 representatives O and PO have respectively 125 and 25 fixed vectors (exact).")


if __name__ == "__main__":
    moment_check()
    orbit_check()

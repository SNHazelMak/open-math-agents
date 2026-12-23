"""Referee: independent checks for C3-C5 (third power) and D1-D3 (offset two).
Run: py -X utf8 -B indep.py
"""
from math import gcd, isqrt
from fractions import Fraction as Fr
from flint import fmpz_mpoly_ctx

ctx = fmpz_mpoly_ctx.get(("z", "h"))
z, h = ctx.gens()


def third_power():
    W = z - 1
    H = z * z + 2 * z - 1
    D = z * z + z - 3
    I = 11 * z + 38
    N = h + 2 * z + 7
    T = (h - 5) * N + I
    J0 = h * H + 1
    U = (5 * N - I) * H + N * (z + 3)
    R = (5 * z - 4) * N - W * I
    # r09 forms
    assert R == h * (5 * z - 4) - z * z + 10
    assert T == h * h + 2 * h * z + 2 * h + z + 3
    assert U == (5 * h - z - 3) * H + N * (z + 3)
    assert R * H - 2 * N == W * U
    A1 = 16 * h**2 + 216 * h * z + 388 * h - 32 * z**4 - 244 * z**3 - 1796 * z**2 - 2262 * z + 2696
    A2 = 32 * h * z**2 + 212 * h * z + 230 * h + 16 * z**2 + 127 * z + 256
    P = (237 - 16 * z) * T * I * H + N * (A1 * T + A2 * D * N)
    F0 = 60 * z**4 + 249 * z**3 + 197 * z**2 - 127 * z - 3
    num = H**5 * P + H**2 * W * U**2 * F0
    Q0, rem = divmod(num, J0)
    assert rem == 0 and Q0 * J0 == num, "Q0 not integral"
    # Expand Q0 in powers of N: substitute h = N - 2z - 7 using a 3-variable ring
    c3 = fmpz_mpoly_ctx.get(("z", "n"))
    zz, nn = c3.gens()
    Qn = Q0.compose(zz, nn - 2 * zz - 7, ctx=c3)
    Hn = zz * zz + 2 * zz - 1
    In = 11 * zz + 38
    coeffs = {}
    for (ez, en), v in Qn.to_dict().items():
        coeffs.setdefault(en, {})[ez] = v
    zpoly = lambda dct: sum((int(v) * zz**int(k) for k, v in dct.items()), c3.from_dict({}))
    const = zpoly(coeffs[0])
    lin = zpoly(coeffs[1])
    assert const == -2 * In**2 * Hn**4 * (11 * zz**2 + 30 * zz - 15)
    assert lin == 2 * In * Hn**3 * (205 * zz**4 + 922 * zz**3 + 656 * zz**2 - 830 * zz + 155)
    # Degree-5 form and low-degree weighted bound
    d = P.to_dict()
    assert max(int(a) + int(b) for a, b in d) == 5
    top = {}
    low = 0
    for (a, b), v in d.items():
        a, b = int(a), int(b)
        if a + b == 5:
            top[b] = int(v)  # coefficient of z^a h^b
        else:
            low += abs(int(v)) * 2**b
    assert low == 229679
    # top form at h = z(1+x): sum_b c_b (1+x)^b ; compare with stated polynomial
    import sympy as sp
    x = sp.symbols("x")
    form = sp.expand(sum(cb * (1 + x)**b for b, cb in top.items()))
    assert form == 16*x**5+360*x**4+758*x**3-1652*x**2-3060*x-1054, form
    # gcd(J0,N,I) | 844 : integer identity 1331*J0(-2z-7) = I*q + 844
    zs = sp.symbols("z")
    Jsub = sp.expand(1331 * ((-2*zs-7)*(zs**2+2*zs-1) + 1))
    q, r = sp.div(Jsub, 11*zs+38, zs)
    assert r == 844 and all(cc == int(cc) for cc in sp.Poly(q, zs).all_coeffs())
    # size: for 0<=x<1/2 the degree-5 form is negative and |form|<130 (x^2+4x+3)^2
    for k in range(0, 501):
        xv = Fr(k, 1000)
        fv = form.subs(x, sp.Rational(k, 1000))
        assert fv < 0 and -fv < 130 * (xv*xv + 4*xv + 3)**2
    print("third-power algebra (flint, independent): OK")


def small_box():
    tot = c1 = c2 = 0
    z0 = 1001
    while z0 % 54 != 26:
        z0 += 1
    for zz in range(z0, 96000, 54):
        Hh = zz * zz + 2 * zz - 1
        Ii = 11 * zz + 38
        Dd = zz * zz + zz - 3
        h0 = zz
        while h0 % 18 != 13:
            h0 += 1
        for hh in range(h0, zz * 142 // 100 + 2, 18):
            if not (100 * hh < 142 * zz):
                continue
            tot += 1
            Nn = hh + 2 * zz + 7
            if not any((G * Ii * Hh) % Nn == 0 for G in range(1, 10)):
                continue
            c1 += 1
            Tt = hh * hh + 2 * hh * zz + 2 * hh + zz + 3
            if (Dd * Nn) % Tt == 0:
                c2 += 1
    print("small box total/first/both:", tot, c1, c2)
    assert c2 == 0


def offset_two(E=40):
    """Enumerate partial offset-two second-power data (r08 C4 relations, ordering,
    integrality of v,d,h,p, Z^2<2e^2+2e/L) and test D2/D3 claims."""
    stats = dict(eq=0, lt=0, lt_rad=0)
    for e in range(1, E + 1):
        for Z in range(e + 1, isqrt(2 * e * e + 2 * e) + 1):
            for A in range(1, 2 * Z):
                if (A * Z - 2) % e:
                    continue
                u = (A * Z - 2) // e
                if u <= 0:
                    continue
                for L in range(A + 1, 4 * Z + 2 * A):
                    if gcd(A, L) > 1:
                        continue
                    j = 2 * L - A
                    if j > u:
                        break
                    if (j * Z + 4) % A:
                        continue
                    R = (j * Z + 4) // A
                    if L * Z * Z >= 2 * e * e * L + 2 * e:
                        continue
                    a, m = e * A, e * L - 1
                    if a < 2 or (m * u) % j:
                        continue
                    v = m * u // j
                    Mz = Z * Z // gcd(2, Z)
                    g2 = gcd(2 * e, Mz)
                    if R % g2:
                        continue
                    Mr = Mz // g2
                    r0 = (R // g2) * pow(2 * e // g2, -1, Mr) % Mr if Mr > 1 else 0
                    pstart = a + 1 + ((r0 - (a + 2)) % Mr)
                    for p in range(pstart, m + 1, Mr):
                        hz = 2 * e * (p + 1) - R
                        assert hz % Mz == 0
                        if hz <= 0:
                            continue
                        hh = hz // Z
                        if (2 * hh) % Z or (hh * (A * Z - 2)) % (j * Z):
                            continue
                        b = 2 * hh // Z
                        d = hh * (A * Z - 2) // (j * Z)
                        stats['pre'] = stats.get('pre', 0) + 1
                        if d < v:
                            continue
                        C = gcd(u, j)
                        U, J = u // C, j // C
                        assert m % J == 0 and b % J == 0
                        wn = 2 * (b + j + 2 * A)
                        assert wn % e == 0
                        w = wn // e
                        Fv = U * e * R - J * Z * Z
                        assert A * Fv == 2 * (2 * e * U - J * Z) and Fv > 0
                        c = Fr(w * Fv - 16 * U, 4 * J)
                        assert 2 * Fv * p == U * R * R + c * J * Z * Z - 2 * Fv
                        if u == j:
                            stats["eq"] += 1
                            f = Fv
                            assert f * w < 28 and (f * w) % 4 == 0 and c.denominator == 1
                        else:
                            stats["lt"] += 1
                            assert c in (0, 1, 2), (e, Z, A, L, p, c)
                            assert (2 * e - R) % J == 0 and J < U < e
                            zl = L * Z
                            if (j * (A * hh + j)) % (zl - 1) == 0:
                                stats["lt_rad"] += 1
                                V = e * U + J * Z
                                B = b // J
                                assert (A * B * Z + 2 * C) % V == 0
                                r = (A * B * Z + 2 * C) // V
                                rho = (A + j) * r - C * A * B
                                assert rho * Z == 2 * (r + C * C) and (2 * (3 * r + C * C)) % A == 0
                                assert e < 8 * C * C and A < 20 * C * C
    print("offset-two partial data (e<=%d):" % E, stats)


if __name__ == "__main__":
    third_power()
    offset_two()
    small_box()


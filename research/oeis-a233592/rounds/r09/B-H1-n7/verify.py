from math import gcd, isqrt

from sympy import Matrix, cancel, symbols


def symbolic_checks():
    c, d, e, b, w, s, H, u, a, t = symbols("c d e b w s H u a t")
    mat = Matrix([[1, 0], [1, 1]])
    prefixes = []
    for digit in (c, d, e, b, w):
        mat *= Matrix([[digit, digit], [1, 0]])
        prefixes.append(tuple(mat))
    X, Y, P, Q = prefixes[-1]
    S, W = s * P + Q, s * X + Y
    T = c * d * e * b * w
    F, K = c * d + c + d, b * w + b + w
    lam, z = H * X / P, H * T / P
    assert (Y * P - X * Q - T).expand() == 0
    assert cancel(lam * S - H * W + z) == 0
    assert cancel(P - e * F * K - d * b * (c + 1) * (w + 1)) == 0
    assert cancel(prefixes[1][2] - F) == 0
    assert cancel(prefixes[2][2] - (e * F + d * (c + 1))) == 0
    assert cancel(F + 1 - (c + 1) * (d + 1)) == 0
    errors = (K / (d * b * w), -(w + 1) / (e * w), 1 / b, -1 / w)
    for (Xi, _, Pi, _), expected in zip(prefixes, errors):
        assert cancel((X * Pi - Xi * P) / T - expected) == 0
    r, L, B, ga, N, R, D = symbols("r L B ga N R D")
    assert cancel(2 * u * z * H * (b * w * r) ** 2 / (w * P)
                  - 2 * u * z ** 2 * r ** 2 * b / (c * d * e)) == 0
    assert cancel((a**2 - u * (a * R / N)**2) * (L * N / ga)**2
                  - (N**2 - u * R**2) * (L * a / ga)**2) == 0
    assert cancel(4 * t * (t + 1) - 3 * (t**2 + 4) - (t - 2) * (t + 6)) == 0
    assert cancel(t * (t + 1) - t**2 - 1 - (t - 1)) == 0
    assert cancel((2 * N**2 - D) - (D + 2 * u * R**2)
                  - 2 * (N**2 - u * R**2 - D)) == 0
    assert pow(2, 14, 29) == 28 and 10**2 % 29 == 13 and 4**2 % 29 == (-13) % 29

    # General prefix through the digit preceding e (C6-C9).
    Xp, Yp, F, Qp, U, Z, J, T0 = symbols("Xp Yp F Qp U Z J T0")
    star = Matrix([[Xp, Yp], [F, Qp]]) * Matrix([[e, e], [1, 0]])
    full = star * Matrix([[b, b], [1, 0]]) * Matrix([[w, w], [1, 0]])
    Xs, _, Ps, _ = star
    Xn, _, Pn, _ = full
    assert cancel(Pn - w * (b * Ps + e * F) - b * Ps) == 0
    assert cancel(Xn * Ps - Xs * Pn - w * e * (Xp * Qp - Yp * F)) == 0
    assert cancel(F * (a**2 * Ps**2 - u * H**2 * Xs**2) - 2 * u * H * Xs * J
                  - u * J**2 / F - F * (a**2 - u * ((H * Xs + J / F) / Ps)**2) * Ps**2) == 0
    assert cancel((2 * u * Z * H * F * Ps / (b * w**2)).subs({w: b}).subs({b: Z * F / J})
                  - 2 * u * H * J**3 * Ps / (F**2 * Z**2)) == 0
    assert cancel(2 * H * (2 * T0 * Z * F / (U * e)) * Ps / (F * Z**2)
                  - 4 * T0 * H * Ps / (Z * U * e)) == 0
    assert cancel(4 * T0**2 * (Z / H)**2 * (1 + 4 * T0 * (H / Z)**2)
                  - 4 * T0**2 * ((Z / H)**2 + 4 * T0)) == 0
    assert cancel((a**2 - u * (a * R / N)**2) * (b * w)**2
                  - a**2 / (N**2 / ((N**2 - u * R**2) * b**2 * w**2))) == 0
    E3, gamma = symbols("E3 gamma")
    assert cancel((ga * r * b * w / (L * B) * Z - J * ga * D * E3 * b * w / gamma)
                  * L * gamma / (ga * b * w) - (gamma * Z * r / B - J * D * L * E3)) == 0
    assert all(4 * i**2 <= 2 * (i + 1)**2 for i in (1, 2))
    assert [(i, j) for i in range(3, 20) for j in range(i + 1, 20)
            if i * j + i + j < 20] == [(3, 4)]
    print("symbolic identities: OK")


def pell_candidates(u):
    s = 1
    while isqrt(1 + u * s * s) ** 2 != 1 + u * s * s:
        s += 1
    r = isqrt(1 + u * s * s)
    norms = []
    for D in range(1, 4 * u + 1):
        if (4 * u) % D:
            continue
        for y in range(1 + isqrt((D * (r - 1)) // (2 * u))):
            x = isqrt(D + u * y * y)
            if x * x - u * y * y == D and gcd(x, y) == 1:
                norms.append(D)
                break
    return r, s, norms


def integer_gap_checks():
    P, X, T, k, S, F, b, e, w, s, U, Ps = symbols("P X T k S F b e w s U Ps")
    W = (X*S+T)/P
    R = k*T**2/P**2
    a2 = (k*W**2-R)/S**2
    M = k*T*F/(P*b)
    Xs = (X*Ps-T/b)/P
    delta = a2-k*X**2/P**2
    q = 2*S*X/T
    E = S*s*X+s*P*W
    t = 2*s*P*X/T
    assert cancel((E+s*T)-2*s*P*W) == 0
    assert cancel(2*S*W*t/(E+s*T)-q) == 0
    assert cancel((k+R-2*k*T/P)*(k+R+2*k*T/P)-(k-R)**2) == 0
    assert cancel((P**2*R*F**2).subs(T, U*e*b*w) - k*U**2*(b*e*w*F)**2) == 0
    assert cancel(M**2-k*R*F**2/b**2) == 0
    assert cancel(delta-2*k*T*X/(P**2*S)) == 0
    assert cancel(a2/delta-(q+4)/4) == 0
    assert cancel(F*(a2*Ps**2-k*Xs**2)-2*Xs*M-R*F/b**2-delta*F*Ps**2) == 0
    T0 = (q+4)/(4*b**2*w**2)
    assert cancel(4*T0**2*(1+4*T0)-(q+4)**2*((b*w)**2+q+4)/(4*(b*w)**6)) == 0
    print("integer-gap identities: OK")


def check_cases():
    pairs = []
    coprime = []
    central = []
    for u in range(2, 25):
        if any(u % (p * p) == 0 for p in range(2, isqrt(u) + 1)):
            continue
        R, S, norms = pell_candidates(u)
        print(u, R, S, norms)
        for f in range(1, 1 + isqrt(24 // u)):
            v = u * f * f
            pairs.append((u, f))
            for D in norms:
                if v > 9:
                    for t in range(1, 4):
                        den = D * t * (t + 1)
                        num = 2 * den + D * t**2 + min(2 * D * t**2, 4)
                        if v * den**2 < num**2:
                            coprime.append((u, f, D, t))
                if v >= 16 and v * D**2 < (3 * D + 4)**2:
                    central.append((u, f, D))
    print("pairs", len(pairs))
    print("coprime with v>9", coprime)
    print("r=1 with v>=16", central)


if __name__ == "__main__":
    symbolic_checks()
    integer_gap_checks()
    check_cases()

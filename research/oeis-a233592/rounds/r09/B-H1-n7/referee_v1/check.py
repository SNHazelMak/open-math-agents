"""Independent exact checks for B-H1-n7 claims C1-C11."""
from math import gcd, isqrt

from sympy import Matrix, QQ, cancel, symbols, sqrt as ssqrt


def legendre(a, p):
    return pow(a % p, (p - 1) // 2, p)


def fundamental_norm1(u):
    """Smallest s>0 with 1+u s^2 square; return (R, S)."""
    s = 1
    while True:
        n = 1 + u * s * s
        r = isqrt(n)
        if r * r == n:
            return r, s
        s += 1


def all_primitive_norms(u, bound_y=None):
    """All D|4u that occur as x^2-u y^2 with gcd(x,y)=1, x>0, y>=0.
    Search y up to a safe multiple of the author's bound, using the
    fundamental norm-1 unit to reduce.
    """
    R, S = fundamental_norm1(u)
    # Author bound: y^2 <= D(R-1)/(2u) <= 4u(R-1)/(2u) = 2(R-1)
    author_max = isqrt(2 * (R - 1)) + 2
    # Independent: any solution with 0 < x-y*sqrt(u) and x+y*sqrt(u)
    # can be reduced by eps until x+y*sqrt(u) < sqrt(D)*eps, hence
    # y < sqrt(D)*S*something. Use y <= 4*u*S which is far beyond the
    # fundamental range (S is the unit's coefficient).
    ymax = 4 * u * S + 5
    found = {}
    for y in range(0, ymax + 1):
        # x^2 = D + u y^2, D|4u, so x^2 - u y^2 is a positive divisor of 4u
        # Check every x with x^2 > u y^2 and x^2 - u y^2 <= 4u
        base = u * y * y
        # x from isqrt(base)+... up to isqrt(base+4u)
        x_lo = isqrt(base)
        if x_lo * x_lo == base:
            x_lo += 1  # D>0
        else:
            x_lo += 1
        x_hi = isqrt(base + 4 * u)
        for x in range(x_lo, x_hi + 1):
            D = x * x - base
            if D <= 0 or (4 * u) % D:
                continue
            if gcd(x, y) == 1:
                found.setdefault(D, (x, y))
    return R, S, sorted(found), author_max, ymax, found


def check_pell():
    print("=== Pell norms ===")
    mismatches = []
    for u in range(2, 25):
        if any(u % (p * p) == 0 for p in range(2, isqrt(u) + 1)):
            continue
        R, S, norms, amax, ymax, found = all_primitive_norms(u)
        # author's list via their bound only
        author = []
        for D in range(1, 4 * u + 1):
            if (4 * u) % D:
                continue
            hit = False
            ycap = 1 + isqrt((D * (R - 1)) // (2 * u))
            for y in range(ycap):
                x = isqrt(D + u * y * y)
                if x * x - u * y * y == D and gcd(x, y) == 1:
                    hit = True
                    break
            if hit:
                author.append(D)
        extra = [D for D in norms if D not in author]
        missing = [D for D in author if D not in norms]
        # solutions outside the author y-cap but still primitive of norm D|4u
        outside = []
        for D, (x, y) in found.items():
            ycap = 1 + isqrt((D * (R - 1)) // (2 * u))
            if y >= ycap:
                outside.append((D, x, y, ycap))
        print(f"u={u} unit=({R},{S}) norms={norms} author={author} extra={extra} outside_cap={outside}")
        if extra or missing or outside:
            mismatches.append(u)
    print("mismatches", mismatches)


def check_29():
    print("=== u=13, p=29 ===")
    p = 29
    squares = sorted({(i * i) % p for i in range(p)})
    print("squares", squares)
    print("legendre(2)", legendre(2, p), "2^14", pow(2, 14, p))
    for D in (1, 4, 13, 52):
        r = D % p
        two = (2 * D) % p
        print(
            f"D={D} mod29={r} square={r in squares} 2D mod29={two} "
            f"2D square={two in squares} legendre(2D)={legendre(two, p)}"
        )
    # Also every divisor of 4*13=52
    print("all D|52:")
    for D in range(1, 53):
        if 52 % D:
            continue
        two = (2 * D) % p
        print(f"  D={D} 2D%29={two} square={legendre(two, p)==1}")


def check_c11_identity_and_gap():
    print("=== C11 identities ===")
    a, k, X, P, T, S, F, b, w, Ps, Xs, M, R, q = symbols(
        "a k X P T S F b w Ps Xs M R q", positive=True
    )
    # R = k T^2 / P^2, W = (X S + T)/P, a^2 = (k W^2 - R)/S^2
    RR = k * T**2 / P**2
    W = (X * S + T) / P
    a2 = (k * W**2 - RR) / S**2
    delta = a2 - k * X**2 / P**2
    assert cancel(delta - 2 * k * T * X / (P**2 * S)) == 0
    assert cancel(a2 / delta - (2 * S * X / T + 4) / 4) == 0
    # equality case of the flawed integral rewrite: product == (k-R)^2, not >
    rho = k * T / P
    assert cancel((k + RR - 2 * rho) * (k + RR + 2 * rho) - (k - RR) ** 2) == 0
    print("product equals (k-R)^2 exactly; the writeup's '>' is false")

    # If R>=a^2 and k<(a+1)^2 then (sqrt k - sqrt R)^2 < 1.
    # Exact rational certificate: for integers a>=1, R>=a*a, k<=a*a+2*a,
    # (k+R)^2 - 4*k*R = (k-R)^2 <= (2*a)^2, but the positive integer
    # k+R-2*rho >=1 would require rho <= (k+R-1)/2 and rho^2=k R.
    # Show no positive integers a>=2, k, R with a*a <= R < k <= a*a+2*a
    # and rho^2 = k*R, k+R-2*rho >= 1, rho = k*T/P integer, can occur? 
    # The sqrt argument forbids it. Search small a.
    bad = []
    for aa in range(1, 30):
        for kk in range(aa * aa + 1, aa * aa + 2 * aa + 1):
            for RR in range(aa * aa, kk):
                # rho^2 = kk*RR must be square
                prod = kk * RR
                r = isqrt(prod)
                if r * r != prod:
                    continue
                if kk + RR - 2 * r >= 1:
                    bad.append((aa, kk, RR, r, kk + RR - 2 * r))
    print("integral equality-case survivors (should be empty)", bad[:10], "count", len(bad))


def check_c6_c8_bounds():
    print("=== C6/C8 numeric bound shapes ===")
    # z>=3, H>z => 1/H^2 + 4/z^2 < 1
    worst = max(1 / (z + 1) ** 2 + 4 / z**2 for z in range(3, 50))
    print("worst 1/H^2+4/z^2 with H=z+1", worst)
    # F<20 forces only (3,4) among strictly increasing c<d, c>=3
    pairs = [(c, d, c * d + c + d) for c in range(3, 30) for d in range(c + 1, 40)
             if c * d + c + d < 20]
    print("F<20 pairs", pairs)


def check_split_sign():
    print("=== general prefix cut sign ===")
    # For an arbitrary positive prefix of length m, then e,b,w,
    # check lambda-style identity sign: X P_* - X_* P = +/- T/b
    c, d, e, b, w = symbols("c d e b w", positive=True)
    p1, p2, p3, p4, p5, p6 = symbols("p1 p2 p3 p4 p5 p6", positive=True)
    prefix_digits = [
        [c],
        [c, d],
        [c, d, e],
        [p1, p2, p3, p4],
        [p1, p2, p3, p4, p5, p6],
    ]
    for digs in prefix_digits:
        mat = Matrix([[1, 0], [1, 1]])
        for x in digs:
            mat *= Matrix([[x, x], [1, 0]])
        # now append e,b,w if not already using those names; use fresh symbols
        ee, bb, ww = symbols("ee bb ww", positive=True)
        star = mat * Matrix([[ee, ee], [1, 0]])
        full = star * Matrix([[bb, bb], [1, 0]]) * Matrix([[ww, ww], [1, 0]])
        Xs, _, Ps, _ = star
        X, _, P, _ = full
        U = 1
        for x in digs:
            U *= x
        T = U * ee * bb * ww
        diff = cancel((X * Ps - Xs * P) - T / bb)
        print(digs, "X Ps - Xs P - T/b =", diff)


def check_c10_divisibility_logic():
    print("=== g_a and r may share factors; product still divides if r|E3 and g_a|E' ===")
    # abstract valuation check already in the report text; nothing numeric.
    # Confirm (c+1, F)=1 symbolically
    c, d = symbols("c d", positive=True)
    F = c * d + c + d
    assert cancel((c + 1) * (d + 1) - 1 - F) == 0
    print("F=(c+1)(d+1)-1, so gcd(F,c+1)=1")


def check_defect_constants():
    print("=== C2 numerical constants ===")
    # (t^2+4)/(t(t+1)) <= 4/3 for t>=2
    for t in range(2, 30):
        assert 3 * (t * t + 4) <= 4 * t * (t + 1)
        assert t * t + 1 <= t * (t + 1)
    # t>=4 => (t^2+4)/(t(t+1)) <= 1
    for t in range(4, 30):
        assert t * t + 4 <= t * (t + 1)
    print("constants OK")
    # uf^2<25 pairs
    pairs = []
    for u in range(2, 25):
        if any(u % (p * p) == 0 for p in range(2, isqrt(u) + 1)):
            continue
        f = 1
        while u * f * f < 25:
            pairs.append((u, f, u * f * f))
            f += 1
    print("pair count", len(pairs), pairs)


if __name__ == "__main__":
    check_pell()
    check_29()
    check_c11_identity_and_gap()
    check_c6_c8_bounds()
    check_split_sign()
    check_c10_divisibility_logic()
    check_defect_constants()

"""Independent exact checks for r08/test2. Integer arithmetic only, plus sympy identities."""
from math import gcd, isqrt, lcm
from fractions import Fraction
import sympy as sp


def is_good(k, a):
    g = k - a * a
    return g > 0 and (2 * a * a) % g == 0


def orbit(k, depth):
    a = isqrt(k)
    A, B, C, D, P = a, a, 1, 0, a
    rows = []
    for i in range(1, depth + 1):
        F = A * A - k * C * C
        N = abs(F)
        rows.append((i, A, B, C, D, P, F, N))
        if i == depth:
            break
        b = (abs(A * B - k * C * D) + isqrt(k * P * P)) // N
        A, B, C, D, P = A * b + B, A * b, C * b + D, C * b, P * b
    return rows


def exact_floor_digit(A, B, C, D, k):
    """floor(x) for x = [-(AB-kCD) + det*r] / F by integer comparison."""
    F = A * A - k * C * C
    det = A * D - B * C
    alpha = -(A * B - k * C * D)  # rational part times F? x = (alpha + det*r)/F
    # Compare (alpha + det*r)/F with integer n: sign of (alpha - n F)^2 ? det^2 k, careful with signs.
    # Use binary search on n via (alpha + det*r) ? n F.
    # x > 0 for genuine prefixes. Bound: digit < some large value from conjugate growth.
    lo, hi = 0, 10**9
    # expand bound if needed
    while True:
        # test x >= hi
        if _ge(alpha, det, F, k, hi):
            lo = hi
            hi *= 2
            if hi > 10**18:
                raise RuntimeError('digit bound')
        else:
            break
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if _ge(alpha, det, F, k, mid):
            lo = mid
        else:
            hi = mid
    return lo


def _ge(alpha, det, F, k, n):
    """(alpha + det*r)/F >= n, exact."""
    # (alpha - n F) + det * r >= 0 if F>0; flip if F<0.
    left = alpha - n * F
    # left + det * r >= 0
    if det == 0:
        return (left >= 0) if F > 0 else (left <= 0)
    # left + det * r >= 0 iff left >= -det r or depending.
    # Move: if we want left + det*r >= 0.
    # Case det>0: det*r >= -left iff if -left<=0 then true if left>=0 else r >= -left/det
    # Equivalent square comparison after isolating.
    # left + det*r >= 0
    # If F>0 this is the inequality direction for x>=n; caller already uses F in left.
    # Isolate sqrt: det*r >= -left. If det>0: r >= -left/det. If det<0: r <= -left/det (inequality flips).
    if det > 0:
        # r >= -left/det, always true if -left<=0 i.e. left>=0
        if left >= 0:
            return True
        # det*r >= -left > 0, square: det^2 k >= left^2
        return det * det * k >= left * left
    else:
        # det<0: det*r >= -left iff r <= -left/det (dividing by negative flips)
        # if -left/det < 0 i.e. left and det same? det<0, -left/det < 0 iff -left > 0 iff left < 0
        # simpler: det*r + left >= 0 iff left >= -det*r = |det|*r
        # so left >= |det|*r. If left<=0, false. If left>0, left^2 >= det^2 k.
        if left <= 0:
            return False
        return left * left >= det * det * k


def den_of(num, den):
    g = gcd(num, den)
    den //= g
    return abs(den)


def heights(A, B, C, D, P, k):
    F = abs(A * A - k * C * C)
    G = abs(B * B - k * D * D)
    d = F // gcd(F, 4 * A * A)
    e = G // gcd(G, 4 * B * B) if B else 1
    S = A * D + B * C
    h = P // gcd(P, S)
    return d, e, h, F, G, S


def check_c1_and_floor(limit, depth):
    floor_bad = c1_bad = sign_bad = 0
    checked = units = 0
    for k in range(2, limit + 1):
        a = isqrt(k)
        if a * a == k or is_good(k, a):
            continue
        rows = orbit(k, depth)
        prev_d = None
        for i, A, B, C, D, P, F, N in rows:
            b_formula = (abs(A * B - k * C * D) + isqrt(k * P * P)) // N
            b_exact = exact_floor_digit(A, B, C, D, k)
            if b_formula != b_exact:
                floor_bad += 1
                if floor_bad <= 5:
                    print('floor mismatch', k, i, b_formula, b_exact)
            if i < 2:
                continue
            d, e, h, Fab, Gab, S = heights(A, B, C, D, P, k)
            # Q+4 = 4k P^2 / (Fab*Gab), Q = that - 4
            num4 = 4 * k * P * P
            den4 = Fab * Gab
            # reduced Q+4
            g4 = gcd(num4, den4)
            Q4 = Fraction(num4, den4)
            Q = Q4 - 4
            m = gcd(d, e, h)
            # den Q
            if Q.denominator != d * e // (m * m):
                c1_bad += 1
                if c1_bad <= 5:
                    print('denQ', k, i, Q.denominator, d, e, h, m)
            # c^2 | num(Q+4)
            c = h // m
            if Q4.numerator % (c * c):
                c1_bad += 1
                if c1_bad <= 8:
                    print('c2num', k, i, c, Q4)
            # lcm ratio
            to = (d // m) * (e // m) // (gcd(d, e) // m)  # t*o? check formula lcm/h = t*o/c
            L = lcm(d, e)
            if Fraction(L, h) != Fraction(d * e // (m * m) * m // gcd(d, e) * gcd(d, e) // m, h):
                pass
            # unit iff den Q = 1 iff d==e and d|h
            is_unit = Q.denominator == 1
            crit = (d == e and h % d == 0)
            if is_unit != crit:
                c1_bad += 1
                if c1_bad <= 8:
                    print('unit', k, i, d, e, h, Q)
            if is_unit:
                units += 1
            # FG sign: Q+4 > 0 so FG < 0 as signed
            Gs = B * B - k * D * D
            if F * Gs >= 0:
                sign_bad += 1
            checked += 1
            prev_d = d
    print('c1/floor', 'k<=', limit, 'steps', checked, 'floor_bad', floor_bad,
          'c1_bad', c1_bad, 'sign_bad', sign_bad, 'units', units)


def check_c2():
    n = sp.symbols('n', integer=True, nonnegative=True)
    a = 6 * n + 2
    k = a * a + 8 * n + 3
    # nongood: 8*(2*a*a) % (8n+3) == 1
    mod = 8 * n + 3
    assert sp.simplify(sp.Mod(8 * (2 * a * a), mod) - 1) == 0 or sp.expand(8 * (2 * a * a) - 1) % sp.Poly(mod, n) is not None
    rem = sp.div(sp.expand(8 * (2 * a * a) - 1), mod, domain='QQ')[1]
    assert rem == 0
    # build matrices symbolically and compare ratio at i=4
    A, B, C, D, P = a, a, 1, 0, a
    digits = [9 * n + 3, 72 * n + 30, 72 * n + 34]
    ds = []
    for i, b in enumerate([a] + digits, start=1):
        F = sp.expand(A * A - k * C * C)
        Fab = sp.simplify(-F if i % 2 else F)  # expect sign (-1)^i
        # compute d = |F|/gcd(|F|, 4 A^2) symbolically is hard; evaluate on many n
        if i >= 3:
            ds.append((A, C, F))
        if i == 4:
            break
        A, B, C, D, P = sp.expand(A * b + B), sp.expand(A * b), sp.expand(C * b + D), sp.expand(C * b), sp.expand(P * b)
    bad = 0
    for n0 in range(0, 40):
        k0 = (6 * n0 + 2) ** 2 + 8 * n0 + 3
        rows = orbit(k0, 6)
        # digits
        digs = []
        A, B, C, D, P = isqrt(k0), isqrt(k0), 1, 0, isqrt(k0)
        for i in range(1, 5):
            N = abs(A * A - k0 * C * C)
            b = (abs(A * B - k0 * C * D) + isqrt(k0 * P * P)) // N
            digs.append(b)
            A, B, C, D, P = A * b + B, A * b, C * b + D, C * b, P * b
        expect = [6 * n0 + 2, 9 * n0 + 3, 72 * n0 + 30, 72 * n0 + 34]
        if digs != expect:
            bad += 1
            print('digits', n0, digs, expect)
        # ratio at i=4: use matrix after 3 updates? orbit rows[3] is i=4
        i, A, B, C, D, P, F, N = rows[3]
        d, e, h, *_ = heights(A, B, C, D, P, k0)
        # previous e is d of i=3
        i3, A3, B3, C3, D3, P3, F3, N3 = rows[2]
        d3, _, _, *_ = heights(A3, B3, C3, D3, P3, k0)
        ratio = Fraction(lcm(d, d3), h)
        pred = Fraction(8 * n0 + 3, 12 * n0 + 5)
        if ratio != pred:
            bad += 1
            print('ratio', n0, ratio, pred, d, d3, h)
        # also i>=5 should satisfy inequality
        prev = d3
        for i, A, B, C, D, P, F, N in rows:
            if i < 4:
                dd, _, _, *_ = heights(A, B, C, D, P, k0)
                prev = dd
                continue
            dd, _, hh, *_ = heights(A, B, C, D, P, k0)
            if i >= 5 and lcm(dd, prev) <= hh:
                bad += 1
                print('late fail', n0, i)
            prev = dd
    print('c2 bad', bad)


def check_c11(limit, depth):
    bad = val_bad = 0
    checked = 0
    for k in range(2, limit + 1):
        a = isqrt(k)
        if a * a == k or is_good(k, a):
            continue
        rows = orbit(k, depth)
        prev = None
        for i, A0, B0, C0, D0, P, F0, N in rows:
            if i < 2:
                continue
            # strip contents
            g1 = gcd(A0, C0)
            g2 = gcd(B0, D0)
            A, C = A0 // g1, C0 // g1
            B, D = B0 // g2, D0 // g2
            R = abs(A * D - B * C)
            V = gcd(R, A * D + B * C)
            F = abs(A * A - k * C * C)
            G = abs(B * B - k * D * D)
            gF = gcd(F, 4 * A * A)
            gG = gcd(G, 4 * B * B)
            G1 = gcd(F, 4 * k)
            G2 = gcd(G, 4 * k)
            d, e, h, *_ = heights(A0, B0, C0, D0, P, k)
            m = gcd(d, e, h)
            c = h // m
            t = d * e // gcd(d, e) ** 2
            Q4 = Fraction(4 * k * P * P, abs(F0) * abs(B0 * B0 - k * D0 * D0))
            I_num = Q4.numerator // (c * c)
            I_prim = 4 * k * V * V // (gF * gG)
            I_auth = 4 * k * V * V // (G1 * G2) if G1 and G2 else None
            if I_num != I_prim or not (t * I_num == Q4 * (Fraction(lcm(d, e), h) ** 2)):
                bad += 1
                if bad <= 5:
                    print('I mismatch', k, i, I_num, I_prim, I_auth)
            if I_auth != I_prim:
                bad += 1
                if bad <= 8:
                    print('G1 mismatch', k, i, G1, gF, G2, gG, 'v2', (F & -F).bit_length() - 1)
            # odd valuation formula
            if prev is not None:
                pass
            checked += 1
    print('c11', 'k<=', limit, 'steps', checked, 'bad', bad)


def check_c12():
    k = 7
    rows = orbit(k, 4)
    i, A, B, C, D, P, F, N = rows[3]
    d, e, h, *_ = heights(A, B, C, D, P, k)
    # previous
    A3, B3, C3, D3, P3 = rows[2][1:6]
    d3, _, _, *_ = heights(A3, B3, C3, D3, P3, k)
    ratio0 = Fraction(lcm(d, d3), h)
    H = [[8, 21], [3, 8]]
    # find d0 with H^{d0} ≡ I mod P
    M = H
    d0 = None
    I = [[1, 0], [0, 1]]
    cur = I
    for n in range(1, P * P + 2):
        cur = matmul(cur, H)
        if all(cur[i][j] % P == I[i][j] for i in range(2) for j in range(2)):
            d0 = n
            break
    assert d0
    # apply H^{d0} to M_4
    HM = matpow(H, d0)
    new = matmul(HM, [[A, B], [C, D]])
    nA, nB = new[0]
    nC, nD = new[1]
    nd, ne, nh, *_ = heights(nA, nB, nC, nD, P, k)
    # e is previous column norm denominator. Previous column of new matrix is H * previous column.
    # The report says both rays' heights unchanged. Check d and the second-column denominator.
    print('c12', 'P', P, 'd0', d0, 'ratio', ratio0, 'new_d', nd, 'old_d', d,
          'det', nA * nD - nB * nC, 'x unchanged',
          Fraction(abs(A * B - k * C * D), N) == Fraction(abs(nA * nB - k * nC * nD), abs(nA * nA - k * nC * nC)))


def matmul(X, Y):
    return [[X[0][0] * Y[0][0] + X[0][1] * Y[1][0], X[0][0] * Y[0][1] + X[0][1] * Y[1][1]],
            [X[1][0] * Y[0][0] + X[1][1] * Y[1][0], X[1][0] * Y[0][1] + X[1][1] * Y[1][1]]]


def matpow(H, n):
    R = [[1, 0], [0, 1]]
    while n:
        if n & 1:
            R = matmul(R, H)
        H = matmul(H, H)
        n >>= 1
    return R


def check_c4_identity():
    # j | n^2 (2e-R)(2Z-R) under the relations, as an integer divisibility when quantities are integral.
    n, e, A, L, Z, R, j = sp.symbols('n e A L Z R j', integer=True, positive=True)
    # relations: j = n*L - A, A*R = j*Z + 2*n
    A_ = sp.symbols('A')
    # substitute
    expr = n * (e * L - 1) * (A * Z - n) * R ** 2
    expr2 = expr.subs(A * R, j * Z + 2 * n)
    # better polynomial identity
    # AR - jZ - 2n = 0, j - nL + A = 0
    A, R, j, Z, n, e, L = sp.symbols('A R j Z n e L')
    nm = e * (A + j) - n
    prod = nm * (A * Z - n) * R ** 2
    prod_red = sp.expand(prod.subs(A, (j * Z + 2 * n) / R).subs(j, n * L - A))
    # use ideal membership
    AR = A * R - j * Z - 2 * n
    jj = j - n * L + A
    target = n ** 2 * (2 * e - R) * (2 * Z - R)
    # We claim j divides nm*(AZ-n), and the product times R^2 equals j * (polynomial) + unit * target?
    poly = sp.expand(prod * 1)
    # Reduce mod the two relations by solving A = (j*Z+2*n)/R
    prod_s = sp.together(sp.expand(prod.subs(A, (j * Z + 2 * n) / R)))
    # multiply by R^0 already has R^2 in prod so numerator should be divisible by j
    num, den = sp.fraction(sp.together(prod_s))
    num = sp.expand(num)
    q, r = sp.div(num, j, domain='QQ')
    print('c4 remainder after AR sub', sp.factor(r))
    # full substitution j = nL - A as well, remainder of target comparison
    prod_full = sp.expand(prod.subs({j: n * L - A}))
    # AR = (nL - A)*Z + 2*n = n*L*Z - A*Z + 2*n, not zero unless R matches
    prod_full = sp.expand(prod.subs(j, n * L - A).subs(R, ((n * L - A) * Z + 2 * n) / A))
    num, den = sp.fraction(sp.together(prod_full))
    num = sp.expand(num)
    # should equal n**2 * (2e - R) * (2Z - R) * (positive polynomial in the denominator A)
    target_s = sp.expand((n ** 2 * (2 * e - R) * (2 * Z - R)).subs(R, ((n * L - A) * Z + 2 * n) / A))
    num_t, den_t = sp.fraction(sp.together(target_s))
    print('c4 num/target', sp.factor(sp.together(sp.Integer(1) * num / num_t)))


def check_c6_algebra():
    z, h, d, t, Q = sp.symbols('z h d t Q', positive=True)
    t_ = d * z + h
    Q_ = t_ + z + 1
    B1 = Q_ * z - 1
    B0 = (Q_ ** 2 - 1) * z - Q_
    A0 = sp.together((h * B0 + d * B1) / t_)
    bracket = d * z + h * t_ * z + 2 * h * z ** 2 + 2 * h * z - h + z + 1
    F = sp.simplify(A0 - bracket)
    claimed = sp.simplify((h * (z ** 3 + 2 * z ** 2 - 2 * z - 2) - d) / t_)
    print('c6 F matches', sp.simplify(F - claimed) == 0, 'F', sp.factor(F))
    # small search reproduced
    from math import isqrt
    found = []
    for z0 in (2, 3, 4):
        P = z0 ** 3 + 2 * z0 ** 2 - 2 * z0 - 2
        for F0 in range(2, P):
            for h0 in range(1, isqrt(2 * P + 3) + 1):
                d0, rem = divmod(h0 * (P - F0), 1 + F0 * z0)
                if rem or d0 < 3 or h0 ** 3 * z0 >= 2 * d0 * z0 + 5 * h0 or 3 * h0 >= d0 * z0:
                    continue
                t0 = d0 * z0 + h0
                A0v = d0 * z0 + h0 * t0 * z0 + 2 * h0 * z0 * z0 + 2 * h0 * z0 - h0 + z0 + 1 + F0
                found.append((z0, F0, h0, d0, A0v, A0v % 2, A0v < 2 * (d0 + 1) ** 2))
    print('c6 small', found)
    # z=10 F=2 trial
    z0 = 10
    P = z0 ** 3 + 2 * z0 ** 2 - 2 * z0 - 2
    F0 = 2
    D = (P - F0) // (1 + F0 * z0)
    print('z10 D', D, 'divides', (P - F0) % (1 + 2 * z0) == 0)
    # 2z+1 divides 21
    divs = [d0 for d0 in range(1, 22) if 21 % d0 == 0]
    print('divisors 21', divs)


def check_c7_poly():
    x = sp.symbols('x', positive=True)
    gamma = x * (2 * x + 3) / (2 * x + 1)
    # C/b = (1+gamma)/x, C/w = gamma/x, b0 = b/gamma, w = b + b0 = b(1+1/gamma)
    # z0 = 1 - w/C = 1 - (w/b) / (C/b)
    wb = 1 + 1 / gamma
    Cb = (1 + gamma) / x
    z0 = sp.simplify(1 - wb / Cb)
    expr = sp.simplify(gamma * z0 * (z0 + gamma / x) - 1)
    print('c7 eval', sp.factor(expr))
    # discriminant check for W(W+3)=1
    W = sp.symbols('W')
    print('disc', sp.discriminant(W * (W + 3) - 1, W))


def check_c10_word():
    # word (a,8,12,15,20,42) then q=43? digits b0 unknown.
    # terminal: k = A(At+2B)/(C(Ct+2D)) with matrix of digits a? The report uses M_5 on x_5 = t alpha/q.
    # They give k/a^2 = 2107/1692. Verify by building the word from b1..b5 with trace condition, a free.
    # Digits after a: p,m,v,d,t = 8,12,15,20,42, q=43, z=2, h=2, g=1.
    # Use the matrix product starting from M1 = [[a,a],[1,0]] and apply digits 8,12,15,20, then set trace of x0=0.
    # Report: applying digit matrices to x5=t alpha/q and Tr x0=0 gives k=A(At+2B)/(C(Ct+2D)) with M_5.
    # M_5 is after digits b0..b4, i.e. five factors, index 5 corresponds to before b5?
    # Let's compute both conventions and see which gives 2107/1692.
    q, t = 43, 42
    # alpha^2 = q(alpha+1), S^2 = q(q+4)
    # x5 = t/q * alpha. Trace of x5 is t, yes if alpha has trace q? alpha + alpha' = q? 
    # alpha = (q+S)/2, alpha'=(q-S)/2, trace q. x5 = (t/q) alpha has trace t. Good.
    # Backward: x_i = b_i (x_{i+1}+1)/x_{i+1}? From x_{i+1} = b_i / (x_i - b_i), so x_i = b_i + b_i/x_{i+1} = b_i (x_{i+1}+1)/x_{i+1}.
    # Start from x5 and go back to x0, set trace 0.
    # Use rational functions in alpha.
    S = sp.sqrt(q * (q + 4))
    alpha = (q + S) / 2
    x = t / q * alpha
    for b in (20, 15, 12, 8):
        x = sp.simplify(b * (x + 1) / x)
    # now x = x1. Then b0 = a, x0 = a (x1+1)/x1, trace 0.
    # x0 = a + a/x1. Trace 0 means a + a * (trace of 1/x1? ) this depends on a being integer in Q(S).
    # Better use the matrix formula as stated.
    # Build M from digits b0=a, b1=8,... up to M_5 meaning product of 5 matrices? 
    # The report says M_5 and k/a^2 = 2107/1692.
    # Try product of [[b,b],[1,0]] for b in (8,12,15,20) and (8,12,15,20,42) and with a symbolic.
    a = sp.symbols('a', positive=True)
    for digits in [(a, 8, 12, 15, 20), (8, 12, 15, 20, 42), (a, 8, 12, 15, 20, 42)]:
        A, B, C, D = 1, 0, 0, 1
        # start from identity and right-multiply? The prefix starts at M1=[[a,a],[1,0]]
        if digits[0] == a:
            A, B, C, D = a, a, 1, 0
            use = digits[1:]
        else:
            A, B, C, D = digits[0], digits[0], 1, 0
            use = digits[1:]
        for b in use:
            A, B, C, D = A * b + B, A * b, C * b + D, C * b
        # k = A(At+2B)/(C(Ct+2D))
        k = sp.together(A * (A * t + 2 * B) / (C * (C * t + 2 * D)))
        print(digits[0] if digits[0] != a else 'with a', 'len', len(digits), sp.factor(k))


def indep_min(limit, depth):
    best = {}
    fails = {i: 0 for i in range(4, depth + 1)}
    n = 0
    for k in range(2, limit + 1):
        a = isqrt(k)
        if a * a == k or is_good(k, a):
            continue
        n += 1
        rows = orbit(k, depth)
        prev = None
        for i, A, B, C, D, P, F, N in rows:
            d = abs(F) // gcd(abs(F), 4 * A * A) if i >= 1 else None
            if i >= 4 and prev is not None:
                h = P // gcd(P, A * D + B * C)
                L = lcm(d, prev)
                if L <= h:
                    fails[i] += 1
                if i not in best or L * best[i][1] < h * best[i][0]:
                    best[i] = (L, h, k)
            if i >= 3:
                prev = d
    print('indep', limit, depth, 'nongood', n, 'fails', fails)
    for i, (L, h, k) in sorted(best.items()):
        print(i, k, Fraction(L, h))


def check_z_divides():
    # sample abstract integral parameters satisfying C4 relations and see if Z|n h
    # Use author's shapes for small Z by importing logic lightly.
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        'offset',
        r'C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-friendly-enigma\research\oeis-a233592\rounds\r08\test2\offset.py')
    # don't import main. Reimplement a few shapes and test Z|nh on those with integral h.
    count = hits = 0
    from math import gcd, isqrt
    # reuse a tiny loop: for each shape with integral h for some p, test Z|n*h
    # We'll just call shapes by exec of the function. 
    ns = {}
    with open(r'C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-friendly-enigma\research\oeis-a233592\rounds\r08\test2\offset.py') as f:
        code = f.read().split("if __name__")[0]
    exec(code, ns)
    false = shown = 0
    total = 0
    for n in (1, 2):
        for Z, R, e, j, a, m, z, v in ns['shapes'](n, 12):
            total += 1
            # hZ = 2e(p+1)-R, try p=a+1..m and see if some integral h has Z not dividing n*h
            for p in range(a + 1, m + 1):
                hh, rem = divmod(2 * e * (p + 1) - R, Z)
                if rem or hh <= 0:
                    continue
                if (n * hh) % Z:
                    false += 1
                    if shown < 5:
                        print('Z not div nh', n, Z, R, e, j, a, p, m, hh)
                        shown += 1
                    break
    print('Z|nh samples', total, 'counterexamples among shapes with some p', false)


if __name__ == '__main__':
    check_c2()
    check_c6_algebra()
    check_c7_poly()
    check_c10_word()
    check_c4_identity()
    check_c12()
    check_c1_and_floor(800, 6)
    check_c11(800, 6)
    indep_min(100000, 8)
    check_z_divides()

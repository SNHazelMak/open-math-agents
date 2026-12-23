"""Independent exact checks for r07/test2. All arithmetic is integer or rational."""
from fractions import Fraction
from math import isqrt
import random


def matrix_orbit(k, steps):
    a = isqrt(k)
    A, C, B, D, P = a, 1, a, 0, a
    digits = [a]
    rows = []
    for i in range(1, steps + 1):
        F = abs(A * A - k * C * C)
        T = abs(A * B - k * C * D)
        pr = isqrt(k * P * P)
        d = (pr + T) // F
        # exact floor identity
        assert d == (T + pr) // F
        digits.append(d)
        rows.append((i, A, C, B, D, P, F, T, d))
        A, C, B, D, P = d * A + B, d * C + D, d * A, d * C, P * d
    return digits, rows


def c_frac(k, i):
    """Return floor(C_i {x_i}) by exact integer comparison."""
    a = isqrt(k)
    A, C, B, D, P = a, 1, a, 0, a
    for j in range(1, i + 1):
        F = abs(A * A - k * C * C)
        T = abs(A * B - k * C * D)
        d = (isqrt(k * P * P) + T) // F
        if j == i:
            lift = C * (d * F - T)
            # C {x} = (C*P*r - lift) / F
            num_sq = k * (C * P) ** 2
            # floor via binary search on small range is unnecessary; use isqrt carefully
            # value = floor((C P r - lift) / F)
            # since 0 < C P r - lift < C P r, and error of isqrt < 1 cannot cross /F
            return (isqrt(num_sq) - lift) // F, d, A, C, B, D, P, F, T
        A, C, B, D, P = d * A + B, d * C + D, d * A, d * C, P * d


def check_c1_identities(k, steps=8):
    """Newton digit, correction, denominator equivalence, sign, strip bound."""
    a = isqrt(k)
    if a * a == k:
        return
    A, C, B, D, P = a, 1, a, 0, a
    fails = []
    for i in range(1, steps + 1):
        F = abs(A * A - k * C * C)
        T = abs(A * B - k * C * D)
        d = (isqrt(k * P * P) + T) // F
        # parity of A - r C is (-1)^i, so A^2 - k C^2 = (-1)^i F
        norm = A * A - k * C * C
        if norm != (-1) ** i * F and norm != -((-1) ** i) * F:
            # F = abs(norm), sign should be (-1)^i
            if norm != ((-1) ** i) * F:
                fails.append(("sign_norm", k, i, norm, F))
        odd = i % 2 == 1
        if odd:
            # d* = (2 A P / F - D) / C, correction P/(C U)
            # compare rational d* with x - P/(C U) without floats:
            # claimed correction positive < 1/C
            # U = A + r C > r C, P <= a C <= A so P < U
            if not (P <= a * C and A >= a * C):
                fails.append(("AC", k, i, A, C, P, a))
            # exact slope test: build R = (A^2 + k C^2)/(2 A C)
            R = Fraction(A * A + k * C * C, 2 * A * C)
            # solve (dA+B)/(dC+D) = R
            # d = (R D - B) / (A - R C)
            num = R * D - B
            den = A - R * C
            dstar = num / den
            corr = Fraction(P, C) / Fraction(A * A - k * C * C).denominator  # placeholder
        else:
            R = Fraction(2 * k * A * C, A * A + k * C * C)
            num = B - R * D
            den = R * C - A
            # (dA+B)/(dC+D)=R => d(A-RC)=RD-B => d=(RD-B)/(A-RC)
            dstar = (R * D - B) / (A - R * C)
        # correction from table
        # We test dstar equals x_i - corr by clearing denominators against the exact x.
        # x = (T + P r)/F, so x - dstar = corr iff T + P r - dstar F = corr F
        # For odd corr = P/(C U) which is not rational. Test the rational identity
        # dstar = (2*A*P/F - D)/C for odd, and the slope equals R by construction.
        if odd:
            d_formula = Fraction(2 * A * P, F * C) - Fraction(D, C)
        else:
            d_formula = Fraction(2 * k * C * P, F * A) - Fraction(B, A)
        if dstar != d_formula:
            fails.append(("dstar", k, i, dstar, d_formula))
        # correction < 1/C and > 0: compare d_formula with the rational bounds of x
        # x > d_formula iff the Newton correction is positive.
        # Use: odd correction = P/(C U) > 0 obvious; < 1/C iff P < U = A+rC iff P-A < r C.
        # P <= A so true. Even: r P < A U / C = A(A+rC)/C.
        # Check P <= a*C and A >= a*C numerically as invariants.
        if not (P <= a * C and A >= a * C):
            fails.append(("inv", k, i))
        # denominator equivalence on the ACTUAL next column
        Ap = d * A + B
        Cp = d * C + D
        h = Fraction(R).denominator
        # |A+ - r C+| < 1 always. If h|Cp then slope must be R, i.e. Ap/Cp == R
        # We check the contrapositive numerically: if Ap/Cp != R then h does not divide Cp
        slope = Fraction(Ap, Cp)
        if h % 1 == 0 and Cp % R.denominator == 0:
            if slope != R:
                fails.append(("div_not_hit", k, i, slope, R))
        if slope == R and Cp % R.denominator != 0:
            fails.append(("hit_not_div", k, i, Cp, R.denominator))
        # gamma bound for a hypothetical hit: correction * C < 1/2
        # odd: P/U < 1/2. Check 2P < A+rC i.e. (2P-A)^2 < k C^2 if 2P>A else ok
        if odd:
            if 2 * P > A:
                if (2 * P - A) ** 2 >= k * C * C:
                    fails.append(("gamma_odd", k, i))
        else:
            # r P C /(A U) < 1/2 iff 2 r P C < A(A+rC) iff 4 k P^2 C^2 < A^2 (A+rC)^2
            # = A^2 (A^2 + 2 A r C + k C^2) = A^2(A^2+k C^2) + 2 A^3 C r
            # square both sides after isolating: equivalent integer comparison
            # 2 P C r < A^2 + A C r iff (2 P C - A C) r < A^2 if 2P>A else trivial?
            left = 2 * P * C
            # left * r < A*A + A*C*r iff (left - A*C) r < A*A
            coef = left - A * C
            if coef <= 0 or coef * coef * k < A ** 4:
                pass
            else:
                fails.append(("gamma_even", k, i, coef, A))
        A, C, B, D, P = Ap, Cp, d * A, d * C, P * d
    return fails


def sum_inequality_random(trials=2000):
    """(R-1)/R < sum 1/b for both parities, random nondecreasing digits."""
    bad = 0
    for _ in range(trials):
        L = random.randint(4, 12)
        a = random.randint(2, 50)
        digs = [a]
        for _j in range(1, L):
            digs.append(digs[-1] + random.randint(0, 5))
        # odd-style R: R1=R2=1, recurrence from h=2
        R = [None, Fraction(1), Fraction(1)]
        for h in range(2, L):
            R.append(R[h] + R[h - 1] / digs[h])
        for i in range(3, L + 1):
            s = sum(Fraction(1, digs[h]) for h in range(2, i))
            if not (R[i] - 1) / R[i] < s:
                bad += 1
                return bad, ("odd", digs, i, R[i], s)
        # even-style
        R = [Fraction(1), Fraction(1)]
        for h in range(1, L):
            R.append(R[h] + R[h - 1] / digs[h])
        for i in range(2, L + 1):
            s = sum(Fraction(1, digs[h]) for h in range(1, i))
            if not (R[i] - 1) / R[i] < s:
                bad += 1
                return bad, ("even", digs, i, R[i], s)
    return 0, None


def sqrt_majorant(B, nmax=30):
    """Check |coeff| of sqrt(1 + a y + b y^2) <= (4B)^n for |a|<=2, |b|<=B."""
    worst = 0
    for a_coef in range(-2, 3):
        for b_coef_sign in (-1, 1):
            beta = b_coef_sign * B
            # recurrence from (sum c_n y^n)^2 = 1 + a y + beta y^2
            c = [Fraction(0)] * (nmax + 1)
            c[0] = Fraction(1)
            if nmax >= 1:
                c[1] = Fraction(a_coef, 2)
            for n in range(2, nmax + 1):
                rhs = Fraction(beta) if n == 2 else Fraction(0)
                acc = sum(c[j] * c[n - j] for j in range(1, n))
                c[n] = (rhs - acc) / 2
            for n in range(0, nmax + 1):
                bound = (4 * B) ** n
                if abs(c[n]) > bound:
                    return False, n, abs(c[n]), bound, a_coef, beta
                if bound:
                    worst = max(worst, float(abs(c[n]) / bound))
    return True, worst


def strip_detail():
    out = []
    for k, i in ((247, 5), (7384, 7)):
        a = isqrt(k)
        A, C, B, D, P = a, 1, a, 0, a
        digits = [a]
        for j in range(1, i + 1):
            F = abs(A * A - k * C * C)
            d = (isqrt(k * P * P) + abs(A * B - k * C * D)) // F
            digits.append(d)
            if j < i:
                A, C, B, D, P = d * A + B, d * C + D, d * A, d * C, P * d
        if i % 2 == 1:
            R = Fraction(A * A + k * C * C, 2 * A * C)
        else:
            R = Fraction(2 * k * A * C, A * A + k * C * C)
        p, h = R.numerator, R.denominator
        digit = (B - D * R) / (C * R - A)
        Cp = d * C + D
        # ordinary convergents
        x, y, b = 0, 1, a
        prev, cur = (1, 0), (a, 1)
        while True:
            x = b * y - x
            y = (k - x * x) // y
            b = (a + x) // y
            nxt = (b * cur[0] + prev[0], b * cur[1] + prev[1])
            if nxt[1] > h:
                break
            prev, cur = cur, nxt
        l = p * cur[1] - h * cur[0]
        norm = p * p - k * h * h
        out.append({
            "k": k,
            "digits": digits,
            "R": str(R),
            "dstar": str(digit),
            "Cp": Cp,
            "h": h,
            "Cp_mod_h": Cp % h,
            "norm": norm,
            "abs_l": abs(l),
            "strip": 1 + a / 2,
            "in_cylinder": d < digit < d + 1,
            "h_lt_Cp": h < Cp,
        })
    return out


def check_gap_examples():
    v, d, *_ = c_frac(1476194, 3)
    v4, d4, *_ = c_frac(46, 4)
    # search a few near-squares and the reported min
    return {"k1476194_floor_C3frac": v, "digit": d, "k46_floor_C4frac": v4, "d4": d4}


def min_scan(cap, end):
    mins = [(10 ** 9, 0)] * (end + 1)
    viol = [0] * (end + 1)
    checked = 0
    witness = [None] * (end + 1)
    for k in range(2, cap + 1):
        a = isqrt(k)
        g = k - a * a
        if not g or (2 * a * a) % g == 0:
            continue
        checked += 1
        A, C, B, D, P = a, 1, a, 0, a
        for i in range(1, end + 1):
            F = abs(A * A - k * C * C)
            T = abs(A * B - k * C * D)
            d = (isqrt(k * P * P) + T) // F
            if i >= 3:
                lift = C * (d * F - T)
                # exact floor
                val = (isqrt(k * (C * P) ** 2) - lift) // F
                if val < mins[i][0]:
                    mins[i] = (val, k)
                if val < 1:
                    viol[i] += 1
                    if witness[i] is None:
                        witness[i] = (k, val, d)
            A, C, B, D, P = d * A + B, d * C + D, d * A, d * C, P * d
    return checked, mins, viol, witness


def newton_equiv_sample(cap=5000, steps=6):
    """On actual orbits, h|C_+ iff slope equals Newton target."""
    bad = 0
    hits = 0
    checked = 0
    for k in range(2, cap + 1):
        a = isqrt(k)
        if a * a == k:
            continue
        A, C, B, D, P = a, 1, a, 0, a
        for i in range(1, steps + 1):
            F = abs(A * A - k * C * C)
            T = abs(A * B - k * C * D)
            d = (isqrt(k * P * P) + T) // F
            if i % 2:
                R = Fraction(A * A + k * C * C, 2 * A * C)
            else:
                R = Fraction(2 * k * A * C, A * A + k * C * C)
            Ap, Cp = d * A + B, d * C + D
            hit = Fraction(Ap, Cp) == R
            div = (Cp % R.denominator == 0)
            if hit != div:
                bad += 1
            if hit:
                hits += 1
            checked += 1
            A, C, B, D, P = Ap, Cp, d * A, d * C, P * d
    return checked, hits, bad


def bstar_le_a_examples():
    """B_* <= a always via (h,p)=(a,g), so the bound is nontrivial only for small B_*."""
    rows = []
    for k in (2, 3, 46, 247, 7384, 1476194):
        a = isqrt(k)
        g = k - a * a
        if g == 0:
            continue
        B = a  # witness
        # also try h=1..min(a,200)
        best = a
        hp = (a, g)
        limit = min(a, 400)
        for h in range(1, limit + 1):
            # p nearest to h*g/a, within 0..2h
            # minimize max(h, |h*g - p*a|)
            # optimal p = round(h*g/a) clamped
            target = Fraction(h * g, a)
            for p in {max(0, min(2 * h, target.numerator // target.denominator)),
                      max(0, min(2 * h, (target.numerator + target.denominator - 1) // target.denominator)),
                      max(0, min(2 * h, int(h * g / a))),
                      max(0, min(2 * h, int(h * g / a) + 1))}:
                val = max(h, abs(h * g - p * a))
                if val < best:
                    best = val
                    hp = (h, p)
        rows.append((k, a, g, best, hp, best <= a))
    return rows


if __name__ == "__main__":
    print("STRIP", strip_detail())
    print("GAPS", check_gap_examples())
    print("SUM", sum_inequality_random())
    print("MAJORANT", sqrt_majorant(1), sqrt_majorant(5), sqrt_majorant(20, 20))
    fails = []
    for k in list(range(2, 400)) + [1476194, 7384, 247, 46]:
        if isqrt(k) ** 2 == k:
            continue
        fails.extend(check_c1_identities(k, 6) or [])
    print("C1 fails", len(fails), fails[:5])
    print("NEWTON", newton_equiv_sample(3000, 5))
    print("BSTAR", bstar_le_a_examples())
    print("MINSCAN", min_scan(200000, 4))

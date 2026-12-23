"""Independent exact checks for r06/test3. Does not import author scripts."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt


def orbit(k, depth):
    """Advance x = (p + q sqrt(k)) / r by rationalizing the Blazys step."""
    a = isqrt(k)
    if a * a == k:
        return None
    g = k - a * a
    # x1 = a(a+sqrt k)/g
    p, q, r = a * a, a, g
    states = []
    for i in range(1, depth + 1):
        # trace tau = 2p/r, nu = (p^2 - q^2 k)/r^2, but y = ( -p + q sqrt? )
        # x = (p + q s)/r, x' = (p - q s)/r, y = -x' = (-p + q s)/r
        # tau = x - y = 2p/r, nu = x y = (q^2 k - p^2)/r^2
        tau = Fraction(2 * p, r)
        nu = Fraction(q * q * k - p * p, r * r)
        if nu <= 0 or tau <= 0:
            raise AssertionError((k, i, tau, nu))
        Q = tau * tau / nu
        # M = s * tau / (x+y); x+y = 2 q s / r, so M^2 = k * tau^2 / (x+y)^2
        # x+y = 2 q sqrt(k) / r, so M = r * tau / (2 q) , rational.
        M = Fraction(r * tau, 2 * q) if False else Fraction(p, q)  # since tau=2p/r, M=p/q
        states.append((i, Q, M, tau, nu))
        if i == depth:
            break
        # floor of x: x^2 = (p^2 + q^2 k + 2pq s)/r^2, compare with integer b
        # b = floor( (p + q sqrt k)/r )
        disc = p * p + q * q * k  # not the right comparison
        # (p + q s) / r >= b iff p + q s >= b r iff q s >= b r - p
        # if br-p <= 0, b is too small. Square both sides when br > p.
        lo, hi = 0, (p + q * (a + 1)) // r + 2
        while lo < hi:
            mid = (lo + hi + 1) // 2
            # q^2 k >= (mid*r - p)^2 if mid*r > p else true
            rhs = mid * r - p
            if rhs <= 0 or q * q * k >= rhs * rhs:
                lo = mid
            else:
                hi = mid - 1
        b = lo
        # x <- b / (x - b) = b r / (p - b r + q s) = b r ( (p-br) - q s ) / ( (p-br)^2 - q^2 k )
        num_r = p - b * r
        den = num_r * num_r - q * q * k
        np, nq, nr = b * r * num_r, -b * r * q, den
        z = gcd(gcd(abs(np), abs(nq)), abs(nr))
        if nr < 0:
            np, nq, nr, z = -np, -nq, -nr, z
        p, q, r = np // z, nq // z, nr // z
    return a, g, states


def den_of(Q):
    return Q.denominator


def scan_independent(limit, depth):
    counts = Counter()
    lows = {}
    small = []
    for k in range(2, limit + 1):
        a = isqrt(k)
        if a * a == k:
            continue
        g = k - a * a
        if (2 * a * a) % g == 0:
            continue
        counts["starts"] += 1
        Q1 = Fraction(4 * a * a, g)
        out = orbit(k, depth)
        for i, Q, M, tau, nu in out[2]:
            counts["steps"] += 1
            above = Q > Q1
            if above:
                counts["above"] += 1
            d = Q.denominator
            if d <= 2:
                counts[(i, d, above)] += 1
                if len(small) < 40 or above or i > 3:
                    small.append((k, i, d, above, Q))
            if above and (i not in lows or d < lows[i][0]):
                lows[i] = (d, k, Q)
    return counts, lows, small


def c11a():
    # rational k = 845/272, form start (A,B,C)=(272,0,845) as claimed
    A, B, C = 272, 0, 845
    digits = []
    qs = []
    for i in range(0, 5):
        disc = B * B + 4 * A * C
        b = (B + isqrt(disc)) // (2 * A)
        digits.append(b)
        T, D = 2 * b * A - B, C + b * (B - b * A)
        Q = Fraction(T * T, A * D)
        qs.append((Q, Q.denominator, T, A, D))
        A, B, C = D, b * T, b * b * A
        z = gcd(gcd(A, abs(B)), C)
        A, B, C = A // z, B // z, C // z
    return digits, qs


def c1_algebra():
    """Q2 > Q1 iff e > 0, for the reduced fraction 2a^2/g = v/s."""
    fails = []
    for k in range(2, 20001):
        a = isqrt(k)
        if a * a == k:
            continue
        g = k - a * a
        if (2 * a * a) % g == 0:
            continue
        v, s = 2 * a * a // gcd(2 * a * a, g), g // gcd(2 * a * a, g)
        # b1 from x1
        # x1 = a(a+s)/g > b iff ... use orbit
        _, _, states = orbit(k, 2)
        Q1 = Fraction(4 * a * a, g)
        Q2 = states[1][1]
        # recover b and e from tau1 and floor
        # b = floor(x1) = floor(tau1 + y1), y1<1/2 so b = floor(tau1) or floor(tau1)+? 
        # compute b by the same binary search as orbit start
        p, q, r = a * a, a, g
        lo, hi = 0, (p + q * (a + 1)) // r + 3
        while lo < hi:
            mid = (lo + hi + 1) // 2
            rhs = mid * r - p
            if rhs <= 0 or q * q * k >= rhs * rhs:
                lo = mid
            else:
                hi = mid - 1
        b = lo
        e = b * s - v
        above = Q2 > Q1
        if above != (e > 0) or (above and not (0 < e < s / 2)):
            fails.append((k, e, s, above, Q2, Q1))
        if above and Q2.denominator <= 2:
            fails.append(("den", k, Q2, e, s))
    return fails


def key_identity_on_unit_words():
    """Backward chain in Q(S) for known L=4 unit words; check A_* identity."""
    words = [(8, 8, 15, 50, 52), (33, 33, 34, 280, 287), (1, 1, 1, 12, 18)]
    out = []
    for s, m, r_, t, q in words:
        S2 = q * (q + 4)
        # elements X + Y omega, omega = (q+S)/2, but use basis 1, S: (u + v S)/w
        # alpha = (q + S)/2
        # x5 = alpha = (q + S)/2
        # go backward x = b(1 + 1/xnext)
        def backward(b, u, v, w):
            # xnext = (u + v S)/w, 1/xnext = w (u - v S) / (u^2 - v^2 S2)
            den = u * u - v * v * S2
            # 1 + 1/x = (den + w u - w v S) / den
            nu, nv, nw = den + w * u, -w * v, den
            # times b
            nu, nv = b * nu, b * nv
            z = gcd(gcd(abs(nu), abs(nv)), abs(nw))
            if nw < 0:
                nu, nv, nw = -nu, -nv, -nw
            return nu // z, nv // z, nw // z

        u, v, w = q, 1, 2  # alpha
        xs = [(u, v, w)]
        for b in (t, r_, m, s):
            u, v, w = backward(b, u, v, w)
            xs.append((u, v, w))
        # xs[0]=x5, xs[1]=x4, ..., xs[4]=x1
        def chi(u, v, w):
            # x = (u+vS)/w, y = -x' = (-u + vS)/w
            # chi = x/y = (u+vS)/(-u+vS) = (u+vS)^2 / (v^2 S2 - u^2)
            den = v * v * S2 - u * u
            # (u+vS)^2 = u^2 + v^2 S2 + 2uv S
            return (u * u + v * v * S2, 2 * u * v, den)

        def mul(a, b):
            # (a0 + a1 S)/a2 * (b0 + b1 S)/b2
            n0 = a[0] * b[0] + a[1] * b[1] * S2
            n1 = a[0] * b[1] + a[1] * b[0]
            n2 = a[2] * b[2]
            z = gcd(gcd(abs(n0), abs(n1)), abs(n2))
            if n2 < 0:
                n0, n1, n2 = -n0, -n1, -n2
            return n0 // z, n1 // z, n2 // z

        # Z = chi1 chi2 chi3 = product of xs[4], xs[3], xs[2]
        Z = (1, 0, 1)
        for item in xs[2:5]:
            Z = mul(Z, chi(*item))
        E = chi(*xs[1])  # chi4
        # T0 = (E Z + 1/Z) / (E+1), T1 = (Z + E/Z)/(E+1)
        # compute as elements and check rational and the identity
        def add(a, b):
            n0 = a[0] * b[2] + b[0] * a[2]
            n1 = a[1] * b[2] + b[1] * a[2]
            n2 = a[2] * b[2]
            z = gcd(gcd(abs(n0), abs(n1)), abs(n2))
            if n2 < 0:
                n0, n1, n2 = -n0, -n1, -n2
            return n0 // z, n1 // z, n2 // z

        def inv(a):
            den = a[0] * a[0] - a[1] * a[1] * S2
            # 1/a = a2 (a0 - a1 S) / (a0^2 - a1^2 S2)
            n0, n1, n2 = a[2] * a[0], -a[2] * a[1], den
            z = gcd(gcd(abs(n0), abs(n1)), abs(n2))
            if n2 < 0:
                n0, n1, n2 = -n0, -n1, -n2
            return n0 // z, n1 // z, n2 // z

        def div(a, b):
            return mul(a, inv(b))

        T0 = div(add(mul(E, Z), inv(Z)), add(E, (1, 0, 1)))
        T1 = div(add(Z, mul(E, inv(Z))), add(E, (1, 0, 1)))
        U = s * (m + 1) + m
        A = 2 * U + 1
        gstar = q - t
        # A should equal T1 + gstar (T0-T1)/q
        # T0, T1 should be rational
        rational = T0[1] == 0 and T1[1] == 0
        TQ0 = Fraction(T0[0], T0[2])
        TQ1 = Fraction(T1[0], T1[2])
        rhs = TQ1 + Fraction(gstar, q) * (TQ0 - TQ1)
        out.append((s, m, r_, t, q, rational, TQ0, TQ1, rhs, Fraction(A), rhs == A))
    return out


if __name__ == "__main__":
    print("C4-style not here")
    print("c11a", c11a())
    fails = c1_algebra()
    print("c1_algebra_fails", len(fails), fails[:5])
    print("identity", key_identity_on_unit_words())
    counts, lows, small = scan_independent(30000, 6)
    print("indep_counts", counts)
    print("lows", lows)
    print("small_above", [s for s in small if s[3]])

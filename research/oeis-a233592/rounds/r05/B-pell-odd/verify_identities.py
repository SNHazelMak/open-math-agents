# Verify the odd-length distinguished-branch identities (C1-C3 of B-pell-odd) on generated words.
# Words: b_1<=...<=b_{L-1} (inner, b_i<=B for i<=L-2, b_{L-1}<=R), distinguished formulas t=2BD/P_L, q=2AD/P_L
# (a cancels), radicand k = A(At+2B)/(C(Ct+2D)) = a^2 * kappa. Integral proxy: a = a_min (k integral), NOT a genuine
# orbit in general (floor(sqrt k) may differ from a). All identities below are algebraic, so they must hold anyway.
# usage: py -X utf8 verify_identities.py L B R
from fractions import Fraction as Fr
from math import isqrt, gcd
import sys, itertools

def sqfree_split(n):
    j = 1; u = 1; m = n; p = 2
    while p * p <= m:
        e = 0
        while m % p == 0:
            m //= p; e += 1
        j *= p ** (e // 2)
        if e % 2: u *= p
        p += 1
    return j, u * m

def mats(word):
    A, B, C, D = 1, 0, 0, 1
    As, Bs, Cs, Ds, Ps = [1], [0], [0], [1], [1]
    P = 1
    for w in word:
        A, B = A * w + B, A * w
        C, D = C * w + D, C * w
        P *= w
        As.append(A); Bs.append(B); Cs.append(C); Ds.append(D); Ps.append(P)
    return As, Bs, Cs, Ds, Ps

def amin_for(kappa):
    # least a>0 with a^2*kappa integral
    n, d = kappa.numerator, kappa.denominator
    # need d | a^2 n, gcd(n,d)=1 -> d | a^2
    a = 1; m = d; p = 2
    while p * p <= m:
        e = 0
        while m % p == 0:
            m //= p; e += 1
        a *= p ** ((e + 1) // 2)
        p += 1
    if m > 1: a *= m
    return a

L = int(sys.argv[1]); Bmax = int(sys.argv[2]); Rmax = int(sys.argv[3])
stats = dict(words=0, checked=0, smallu=0)
smallu_list = []
for pre in itertools.combinations_with_replacement(range(1, Bmax + 1), L - 2):
    for r in range(pre[-1], Rmax + 1):
        inner = list(pre) + [r]
        word1 = [1] + inner  # a = 1 normalisation for t,q (a cancels)
        As, Bs, Cs, Ds, Ps = mats(word1)
        A, B, C, D, PL = As[L], Bs[L], Cs[L], Ds[L], Ps[L]
        if (2 * B * D) % PL or (2 * A * D) % PL:
            continue
        t = 2 * B * D // PL; q = 2 * A * D // PL
        if not (r <= t < q):
            continue
        stats['words'] += 1
        kappa = Fr(A * (A * t + 2 * B), C * (C * t + 2 * D))  # k for a=1
        a = amin_for(kappa)
        k = a * a * kappa
        assert k.denominator == 1
        k = int(k)
        j, u = sqfree_split(k)
        if u == 1:
            continue
        cc2 = q * (q + 4)
        cj, cu = sqfree_split(cc2)
        assert cu == u, (inner, t, q, u, cu)
        c = cj
        X = q + 2
        # genuine-scale continuants with b_0 = a
        As, Bs, Cs, Ds, Ps = mats([a] + inner)
        A1, C1, P1 = As[L - 1], Cs[L - 1], Ps[L - 1]
        AL, CL = As[L], Cs[L]
        # (S1) z integral, f=j-z>=1 (A-global C4)
        assert (j * P1) % A1 == 0
        z = j * P1 // A1; f = j - z
        assert f >= 1
        # (S2) q A^2 = k (q+4) C^2
        assert q * A1 * A1 == k * (q + 4) * C1 * C1
        # Pell normal form
        Pp = a * (P1 // a); Qq = z * C1
        g = gcd(Pp, Qq); Pn, Qn = Pp // g, Qq // g
        Dn = Pn * Pn - u * Qn * Qn
        assert Dn > 0 and (4 * u) % Dn == 0
        assert q * Dn == 4 * u * Qn * Qn and (q + 4) * Dn == 4 * Pn * Pn and c * Dn == 4 * Pn * Qn
        # same ratio as A/(jC)
        assert Fr(A1, j * C1) == Fr(Pn, Qn)
        # U_L = z sqrt(u) eps: A_L = z u c/2, C_L = z X/(2j); a | z u c / 2
        assert 2 * AL == z * u * c and 2 * j * CL == z * X
        assert (z * u * c) % (2 * a) == 0
        # U_{L-1} = mu (1+eps): A_{L-1} c = j (q+4) C_{L-1}
        assert A1 * c == j * (q + 4) * C1
        # t, q in terms of rho = j/z
        rho = Fr(j, z)
        assert t == 2 * rho * r * C1
        assert q == t + 2 * rho * inner[L - 3] * Cs[L - 2] - 2
        # odd-q square-root divisibility c2 u2 | a P'' and c1 | z C_{L-1}
        if q % 2 == 1:
            c1, u1 = sqfree_split(q); c2, u2 = sqfree_split(q + 4)
            assert c == c1 * c2
            assert (a * (P1 // a)) % (c2 * u2) == 0 and (z * C1) % c1 == 0
        # j/gcd(j,f) | X
        assert X % (j // gcd(j, f)) == 0
        # C3(b) general: P | a gcd(P'', w_L), Q | C gcd(z,f)
        Pdd = P1 // a; At = A1 // a; wL = At - Pdd
        assert (a * gcd(Pdd, wL)) % Pn == 0 and (C1 * gcd(z, f)) % Qn == 0
        g4 = gcd(q + 4, c)
        assert Pn == (q + 4) // g4 and Qn == c // g4 and Dn * g4 * g4 == 4 * (q + 4)
        # C1(c): z = f P''/w_L, j = f At / w_L, P/Q = a wL/(f C)
        assert z * wL == f * Pdd and j * wL == f * At and Fr(Pn, Qn) == Fr(a * wL, f * C1)
        # C1(d) unconditional form: q <= 4 u f^2 C^2 / D
        assert q * Dn <= 4 * u * f * f * C1 * C1
        # C2: b_{L-1} formula
        assert Fr(z * (q + 2), 2 * j) - inner[L - 3] * Cs[L - 2] == r * C1
        # C1(e) algebraic form: (A - C r) c = 2 j C (1 + eps'), eps' = (X - c sqrt u)/2, r = j sqrt u
        # rational parts: A c = 2 j C (1 + X/2) - ... check both coordinates:
        #  lhs = A c - C j c sqrt u ; rhs = 2jC + jC X - jC c sqrt u
        assert Fr(A1 * c - 2 * j * C1 - j * C1 * X) == 0
        # C3(c): odd primes l | j, l not | f: l | X and v_l(A_{L-1}) = v_l(j C_{L-1})
        def v(n, p):
            e = 0
            while n % p == 0: n //= p; e += 1
            return e
        jj = j; pp = 2; primes = []
        while pp * pp <= jj:
            if jj % pp == 0:
                primes.append(pp)
                while jj % pp == 0: jj //= pp
            pp += 1
        if jj > 1: primes.append(jj)
        for pp in primes:
            if pp % 2 and f % pp:
                assert X % pp == 0 and v(A1, pp) == v(j * C1, pp)
        stats['checked'] += 1
        if (L - 2) ** 2 > u:
            stats['smallu'] += 1
            smallu_list.append((inner, t, q, u, j, a, f))
print('L', L, 'B', Bmax, 'R', Rmax, stats)
for s in smallu_list[:20]:
    print('u<(L-2)^2 proxy:', s)

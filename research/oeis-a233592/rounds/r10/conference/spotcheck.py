"""Moderator spot-checks for r10 session 1. Run: py -X utf8 -B spotcheck.py
Independent re-implementations (exact integers / Fractions), not imports of the team scripts.
"""
import random
from fractions import Fraction as Fr
from math import gcd, isqrt


# ---------- T1: integer identities of C3-C5 at random (z,h), and the size bound ----------
def t1_polys(z, h):
    W = z - 1
    H = z * z + 2 * z - 1
    D = z * z + z - 3
    I = 11 * z + 38
    N = h + 2 * z + 7
    T = h * h + 2 * h * z + 2 * h + z + 3
    J0 = h * H + 1
    U = (5 * N - I) * H + N * (z + 3)
    A1 = 16*h*h + 216*h*z + 388*h - 32*z**4 - 244*z**3 - 1796*z*z - 2262*z + 2696
    A2 = 32*h*z*z + 212*h*z + 230*h + 16*z*z + 127*z + 256
    P = (237 - 16 * z) * T * I * H + N * (A1 * T + A2 * D * N)
    F0 = 60*z**4 + 249*z**3 + 197*z*z - 127*z - 3
    return W, H, D, I, N, T, J0, U, P, F0


def t1_checks():
    rng = random.Random(7)
    for _ in range(20000):
        z = rng.randint(-10**6, 10**6)
        h = rng.randint(-10**6, 10**6)
        W, H, D, I, N, T, J0, U, P, F0 = t1_polys(z, h)
        if J0 == 0:
            continue
        assert (H**5 * P + H * H * W * U * U * F0) % J0 == 0
        assert T == (h - 5) * N + I
    # size: on the region z >= 96000, z <= h < 1.42 z, P < 0 and |P| < 131 (x^2+4x+3)^2 z^5 < J0 N T / z
    worst = Fr(0)
    for z in [96000, 96026, 10**6, 10**9, 10**15]:
        for num in range(0, 42):
            h = z + (z * num) // 100
            W, H, D, I, N, T, J0, U, P, F0 = t1_polys(z, h)
            assert P < 0
            x = Fr(h, z) - 1
            bound = 131 * (x * x + 4 * x + 3) ** 2 * z**5
            assert -P < bound
            assert J0 * N * T > (x * x + 4 * x + 3) ** 2 * z**6
            worst = max(worst, Fr(-P) / ((x * x + 4 * x + 3) ** 2 * z**5))
        h = (142 * z - 1) // 100
        W, H, D, I, N, T, J0, U, P, F0 = t1_polys(z, h)
        x = Fr(h, z) - 1
        assert P < 0 and -P < 131 * (x * x + 4 * x + 3) ** 2 * z**5
    print("T1 identity mod J0 (20000 random pts) and size bound: OK; max |P|/((x+1)^2(x+3)^2 z^5) =",
          float(worst))


# ---------- Blazys digits, independent implementation via exact floor of (X+Y sqrt k)/Z ----------
def floor_q(X, Y, Z, k):
    # floor((X + Y sqrt k)/Z), Y>0, Z>0
    r = isqrt(k * Y * Y)
    lo = (X + r) // Z
    while Fr(0) or (Z * (lo + 1) - X) <= 0 or (Z * (lo + 1) - X) ** 2 <= k * Y * Y:
        lo += 1
    while (Z * lo - X) > 0 and (Z * lo - X) ** 2 > k * Y * Y:
        lo -= 1
    return lo


def blazys(k, M):
    # x = b (1 + 1/x'), x' = b/(x-b); x = (X + Y sqrt k)/Z
    X, Y, Z = 0, 1, 1
    out = []
    for _ in range(M):
        b = floor_q(X, Y, Z, k)
        out.append(b)
        # x' = b Z / (X - bZ + Y sqrt k) = bZ (X - bZ - Y sqrt k)/((X-bZ)^2 - k Y^2)
        v = X - b * Z
        den = v * v - k * Y * Y
        X2, Y2, Z2 = b * Z * v, -b * Z * Y, den
        if Z2 < 0:
            X2, Y2, Z2 = -X2, -Y2, -Z2
        c = gcd(gcd(X2, Y2), Z2)
        X, Y, Z = X2 // c, Y2 // c, Z2 // c
    return out


def sqfree_split(k):
    u, H, m, p = 1, 1, k, 2
    while p * p <= m:
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        H *= p ** (e // 2)
        u *= p ** (e % 2)
        p += 1
    return u * m, H


def mat(word):
    A, B, C, D = 1, 0, 0, 1
    for b in word:
        A, B, C, D = A * b + B, A * b, C * b + D, C * b
    return A, B, C, D


def t2_checks():
    # (a) independent K-scan: distinguished z via the prefix matrix definition of Lemma 1/4
    #     even L: z = pi_{L-1}/C_{L-1}; odd L: z = H pi_{L-1}/A_{L-1}  (pi = product of the L-1 prefix digits)
    #     cross-checked against the inner-list form a T(I)/P(I), H T(I)/P(I).
    def PT(I):
        x, y = 1, 0
        for d in reversed(I):
            x, y = d * x + d * y, x
        return x + y

    tot = hits = agree = 0
    for a in range(2, 61):
        for g in range(1, 2 * a + 1):
            if (2 * a * a) % g == 0:
                continue
            k = a * a + g
            w = blazys(k, 10)
            u, H = sqfree_split(k)
            tot += 1
            for L in range(4, 11):
                pref = w[:L - 1]
                A1, B1, C1, D1 = mat(pref)
                pi = 1
                for b in pref:
                    pi *= b
                zf = Fr(pi, C1) if L % 2 == 0 else Fr(H * pi, A1)
                I = w[2:L - 1] if L % 2 == 0 else w[1:L - 1]
                Tn = 1
                for d in I:
                    Tn *= d
                zi = Fr((a if L % 2 == 0 else H) * Tn, PT(I))
                agree += (zf == zi)
                if zf.denominator == 1:
                    hits += 1
    print(f"T2 K-scan (independent digits, a<=60, L=4..10): radicands {tot}, integral z {hits}, "
          f"prefix-form == inner-list-form in {agree}/{tot*7}")
    # (b) R | 4k and 0<R<h^2 for odd L>=7 on genuine prefixes (Lemma 4 residue claim needs only the prefix)
    bad = 0
    cnt = 0
    for a in range(2, 41):
        for g in range(1, 2 * a + 1):
            if (2 * a * a) % g == 0:
                continue
            k = a * a + g
            w = blazys(k, 9)
            for L in (7, 9):
                A1, B1, C1, D1 = mat(w[:L - 1])
                gg = gcd(A1, C1)
                N, h = A1 // gg, C1 // gg
                R = N * N - k * h * h
                cnt += 1
                if not (0 < R < h * h and k == (N * N) // (h * h)):
                    bad += 1
    print(f"T2 Lemma 4 residue (genuine odd-L prefixes, L in 7,9, a<=40): {cnt} checked, violations {bad}")


# ---------- T3: hit norm identity N(U_N) = (-1)^N 2 P j / c on good radicands ----------
def t3_checks():
    cnt = 0
    for a in range(1, 151):
        for g in range(1, 2 * a + 1):
            if (2 * a * a) % g:
                continue
            k = a * a + g
            if isqrt(k) ** 2 == k:
                continue
            w = blazys(k, 6)
            # find least N with constant tail from N and x_N = alpha_q
            q = w[-1]
            Nh = None
            for n in range(1, 5):
                if all(b == q for b in w[n:]):
                    Nh = n
                    break
            assert Nh is not None
            cu = q * (q + 4)
            u, c = sqfree_split(cu)
            uk, j = sqfree_split(k)
            assert uk == u, (k, q)
            m = w[0]
            # U_n = A + B sqrt k
            U = [(1, 0), (m, 1)]
            for n in range(1, Nh):
                U.append((w[n] * U[n][0] + w[n - 1] * U[n - 1][0], w[n] * U[n][1] + w[n - 1] * U[n - 1][1]))
            A, B = U[Nh]
            norm = A * A - k * B * B
            P = 1
            for b in w[:Nh]:
                P *= b
            assert Fr(norm) == Fr((-1) ** Nh * 2 * P * j, c), (k, w, norm, P, j, c)
            cnt += 1
    # P1: v2 of A^2 - u C^2 even for u = 5 mod 8 (random large values)
    rng = random.Random(3)
    for _ in range(20000):
        u = 8 * rng.randint(0, 10**4) + 5
        A, C = rng.randint(-10**9, 10**9), rng.randint(-10**9, 10**9)
        n = A * A - u * C * C
        if n:
            v = (n & -n).bit_length() - 1
            assert v % 2 == 0
    print(f"T3 hit-norm identity on {cnt} good radicands (a<=150): OK; P1 random 20000: OK")


def nb17_transfer():
    """Moderator claim: with gcd(N,h)=1, k=j^2 u (u squarefree), R=|N^2-k h^2|>0 and
    q = 4N^2/R (even L, R = k h^2 - N^2) or q = 4k h^2/R (odd L, R = N^2 - k h^2) an integer,
    NB17's argument gives R | 4u * gcd(N,j)^2 (sharper than T2's R | 4k)."""
    cnt = 0
    for k in range(2, 1500):
        if isqrt(k) ** 2 == k:
            continue
        u, j = sqfree_split(k)
        for h in range(1, 120):
            r = isqrt(k * h * h)
            for N in range(max(1, r - 3), r + 5):
                if gcd(N, h) != 1:
                    continue
                R = abs(N * N - k * h * h)
                if R == 0:
                    continue
                q = 4 * N * N if N * N < k * h * h else 4 * k * h * h
                if q % R:
                    continue
                cnt += 1
                d = gcd(N, j)
                assert (4 * u * d * d) % R == 0, (k, h, N, R)
    print(f"NB17 transfer R | 4u gcd(N,j)^2: {cnt} integral-q cases, all OK")


if __name__ == "__main__":
    t1_checks()
    t2_checks()
    t3_checks()
    nb17_transfer()

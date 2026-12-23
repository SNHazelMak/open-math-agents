"""Referee's independent exact check of A-defect-even C1,C2,C4-C7,C10.

Words are generated from the r03 B-distinguished closed forms (even L):
  q = 2 al_{L-1} ga_L / p,  t = 2 s al_{L-1} ga_{L-1} / p,  s <= t < q,
  k = a^2 p^2 q (q+4) / (4 ga_L^2 ga_{L-1}^2),
and a is taken as mult * (least a making k integral), mult = 1,2,3.
The order a <= b_1 is NOT imposed (proxies), so only the algebra is tested.
"""
from fractions import Fraction as Fr
from itertools import combinations_with_replacement as cwr
from math import gcd, prod, isqrt
from collections import Counter
from sympy import factorint as _fi


def factorint(n):
    return {int(p): int(e) for p, e in _fi(int(n)).items()}
import sys


def cont(word):
    # al_0=1, ga_0=0, al_1=ga_1=1; v_{j+1} = b_j v_j + b_{j-1} v_{j-1}, b_0 := 1
    b = (1,) + tuple(word)
    al = [1, 1]
    ga = [0, 1]
    for j in range(1, len(b)):
        al.append(b[j] * al[j] + b[j - 1] * al[j - 1])
        ga.append(b[j] * ga[j] + b[j - 1] * ga[j - 1])
    return al, ga


def mat(ws):
    P, Q, R, S = 1, 0, 0, 1
    for b in ws:
        # [[P,Q],[R,S]] * [[b,b],[1,0]]
        P, Q, R, S = P * b + Q, P * b, R * b + S, R * b
    return P, Q, R, S


def v(p, x):
    x = Fr(x)
    if x == 0:
        return 10**9
    n, d = x.numerator, x.denominator
    r = 0
    while n % p == 0:
        n //= p; r += 1
    while d % p == 0:
        d //= p; r -= 1
    return r


def minimal_a(rho):
    # least a with a^2 rho integral
    return prod(pp ** ((e + 1) // 2) for pp, e in factorint(rho.denominator).items())


def run(L, cap, scap, C):
    for pre in cwr(range(1, cap + 1), L - 2):
        p = prod(pre)
        for s in range(pre[-1], scap + 1):
            word = pre + (s,)
            al, ga = cont(word)
            A1, Gam, A, G = al[L - 1], ga[L - 1], al[L], ga[L]
            assert A * Gam - A1 * G == p  # even L
            q, r1 = divmod(2 * A1 * G, p)
            t, r2 = divmod(2 * s * A1 * Gam, p)
            if r1 or r2 or not (s <= t < q):
                continue
            rho = Fr(p * p * q * (q + 4), 4 * G * G * Gam * Gam)
            a0 = minimal_a(rho)
            C['words', L] += 1
            for mult in (1, 2, 3):
                a = a0 * mult
                kk = a * a * rho
                assert kk.denominator == 1
                k = int(kk)
                if isqrt(k) ** 2 == k:
                    C['square k', L] += 1
                    continue
                check(L, a, k, pre, s, q, t, al, ga, C)


def check(L, a, k, pre, s, q, t, al, ga, C):
    p = prod(pre)
    A1, Gam, A, G = al[L - 1], ga[L - 1], al[L], ga[L]
    B = pre[0]
    z, rz = divmod(a * p, Gam)
    assert rz == 0 and 0 < z < a
    f = a - z
    C['records', L] += 1
    # norm identity
    assert k * G * G == (a * A) ** 2 - z * z
    # cross-check with matrices: H1 matrix of (a,)+word
    P_, Q_, R_, S_ = mat((a,) + pre + (s,))
    assert (P_, R_) == (a * A, G) and S_ == s * Gam
    E = G - s * Gam
    assert E == pre[-1] * ga[L - 2]
    # C1
    assert f % gcd(a, G) == 0 and f % gcd(a, B) == 0
    l = gcd(a, f)
    for pp in factorint(a // l):
        assert 2 * v(pp, G) + v(pp, k) == 2 * v(pp, l)
    if l == 1:
        assert gcd(a, k * G * E) == 1
    # C2
    M = Fr(a * A1, Gam)
    n, h = M.numerator, M.denominator
    assert a < M < a + 1 or True  # a<M always; M<a+1 needs genuine order
    assert M > a
    D = k * h * h - n * n
    assert D > 0 and (4 * k) % D == 0 and (2 * z * n) % D == 0
    assert G % h == 0 and D * (G // h) == 2 * z * n
    assert q * D == 4 * n * n and (q + 4) * D == 4 * k * h * h
    lam = gcd(D, n)
    assert lam == gcd(k, n)
    assert (2 * z) % (D // lam) == 0 and (4 * gcd(k, n)) % (D // lam) == 0
    assert D * (pre[-1] * Gam + E) <= 2 * z * n * h
    assert (D + 2 * n * n) % (a // l) == 0
    # C5 at L=6
    if L == 6:
        _, c, d, e = pre
        assert Fr(a, z) == (1 + Fr(1, c)) * (1 + Fr(1, e)) + Fr(1, d)
        assert z % d == 0
        C['L6 d|z', L] += 1
        # C4 auxiliary identities
        uv = Fr(z * (e + 1), c * e)
        u, vv = uv.numerator, uv.denominator
        H = Fr(c * d * e, z * vv)
        J = Fr(d * (c + 1), vv)
        assert u * H == d * (e + 1) and vv * J == d * (c + 1) and u * J == a * d - z
        assert J.denominator == 1 and (l * H).denominator == 1
        rr = H * J / d
        assert (l * rr).denominator == 1
        n1 = a * (B + 1) * vv - u
        W = a * (s + 1) * H - J
        assert A1 == H * n1 and Gam == B * a * vv * H and G == B * vv * W
        R = k * (B * vv) ** 2 - n1 * n1
        assert R * W == 2 * z * n1
        T = 2 * z * (B + 1) * (c + 1) - R * rr * (s + 1)
        assert T == (2 * z * (e + 1) - R * rr) * J / (a * H)
        assert T == 2 * z - Fr(2 * z * z + R * J * J, a * d)
        assert (l * z * z) % d == 0
    # C6, C7 (U), C10 cuts
    full = (a,) + pre + (s,)
    U = 1
    for i in range(2, L - 1):
        P, Q, R, S = mat(full[:i])          # digits b_0..b_{i-1}
        delta = abs(P * S - Q * R)
        assert delta == prod(full[:i])
        X, _, Y, Y0 = mat(full[i:L - 1])    # b_i..b_{L-2}
        X1, _, Y1, _ = mat(full[i:L])       # b_i..b_{L-1}=s
        N = prod(full[i:L - 1])
        bi = full[i]
        assert Gam == R * X + S * Y and z * Gam == delta * N
        sig = Fr(X1 * Y - X * Y1, N)
        assert abs(sig) == 1
        assert G * Y == Gam * Y1 + sig * R * N
        assert (M * R - P) * N == -sig * z * Y
        K = (S // gcd(S, delta)) * (Y // gcd(Y, Y1))
        assert gcd(Y, Y1) == gcd(Y, Y0)
        assert (z * K) % bi == 0
        U = U * (bi // gcd(bi, K)) // gcd(U, bi // gcd(bi, K))
        C['cuts', L] += 1
        # C10 general cut
        hi = Fr(z * Y, N).denominator
        val = 1 - Fr(2 * Gam * Y1, G * Y)
        for pp, e in factorint(hi).items():
            assert v(pp, val) >= e
            C['C10 primes', L] += 1
        # C7 valuation equality in negative case
        g_ = Gam // h
        for pp in factorint(N):
            if v(pp, N) > v(pp, z) + v(pp, Y):
                C['negative', L] += 1
                assert v(pp, g_ * Y1) == v(pp, z) + v(pp, Y)
                assert v(pp, R) == v(pp, delta) + v(pp, Y1) - v(pp, z)
    assert z % U == 0 and f >= 1 + (a - 1) % U
    m, j = pre[-2], pre[-1]
    assert z % gcd(m, j) == 0
    Um, Uj = m // gcd(m, z), j // gcd(j, z)
    assert gcd(Um, Uj) == 1
    x = Fr(E, Gam) - s - 2
    assert x.denominator % Um != 0 or Um == 1
    for pp, e in factorint(Um).items():
        assert v(pp, x) >= e
    x = Fr(E, Gam) - s
    for pp, e in factorint(Uj).items():
        assert v(pp, x) >= e
    if L == 8:
        _, c, d, e, m, j = pre
        F = c * d + c + d
        K8 = m * j + m + j
        assert (z * (K8 // gcd(m, j))) % d == 0
        assert (z * (F // gcd(F, a * c * d))) % m == 0
        assert z % gcd(d, m) == 0
        for pp in factorint(m):
            if v(pp, m) > v(pp, z):
                assert v(pp, c) == v(pp, d)
                assert v(pp, a * c * e * j * (s + 1)) == v(pp, z)
                C['L8 primes', L] += 1


if __name__ == '__main__':
    C = Counter()
    for box in ((6, int(sys.argv[1]), int(sys.argv[2])),
                (8, int(sys.argv[3]), int(sys.argv[4])),
                (10, int(sys.argv[5]), int(sys.argv[6]))):
        run(*box, C)
        print(dict(C), flush=True)
    # C9 example
    w = (3, 4, 4, 6, 32, 34, 559)
    al, ga = cont(w[1:])
    a = 3; p = prod(w[1:]); Gam = ga[7]
    print('C9 aA\'', a * al[7], 'Gam', Gam, 'E', ga[7 - 1] * w[-1])
    z = Fr(a * p, Gam); print('z', z)
    M = Fr(a * al[7], Gam); n, h = M.numerator, M.denominator
    print('M', M, 'M^2', float(M * M))
    for k in (14, 15):
        print('k', k, 'D', k * h * h - n * n)
    E = w[-1] * ga[6]
    print('C2 bound', Fr(2 * z * n * h, w[-1] * Gam + E))
    for i in range(2, 7):
        P, Q, R, S = mat(w[:i])
        _, _, Y, Y0 = mat(w[i:])
        K = (S // gcd(S, abs(P * S - Q * R))) * (Y // gcd(Y, Y0))
        print('cut', i, 'K', K, 'b_i | zK', (z * K) % w[i] == 0)
    print('C10 gcd(m,j)|z for C9 example:', gcd(34, 559), z)


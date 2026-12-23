"""Exact checks (Fractions) of the identities claimed in report.md, on random words.

Both parities L.  Given a random prefix w_0..w_{L-2} (w_0=a) and random k=uH^2,
define z, the forced last digit s (rational root of the radicand quadratic), and check:
 (E) even L: s = 2zN/(gR) - e/g;  U_L = z omega^2/R;  w_{L-2}^2 n_{L-2} = e g R s + z^2;
             w_{L-3}^2 |n_{L-3}| = eps g R (s+1) - z^2, eps=g-e = D_{L-2}/h;  Lean rad holds with t=G/delta.
 (O) odd  L: A_L = 2kzhN/(HR), C_L = z(N^2+kh^2)/(HR), i.e. U_L = (z sqrt(u)/R) omega^2 with R=N^2-kh^2;
             Lean rad holds with t=G/delta.
Here omega = N + h sqrt k, N/h = A_{L-1}/C_{L-1} reduced, g = gcd.  Elements of Q(sqrt k) are pairs (x,y)=x+y sqrt k.
"""
import random
from fractions import Fraction as Fr
from math import gcd


def mat(word):
    A, B, C, D = 1, 0, 0, 1
    for b in word:
        A, B, C, D = A * b + B, A * b, C * b + D, C * b
    return A, B, C, D


def mul(x, y, k):
    return (x[0] * y[0] + k * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def check(L, rng):
    a = rng.randint(2, 30)
    word = [a]
    for _ in range(L - 2):
        word.append(word[-1] + rng.randint(0, 25))
    u = rng.choice([2, 3, 5, 6, 7, 10, 11, 13])
    H = rng.randint(1, 40)
    k = u * H * H
    A1, B1, C1, D1 = mat(word)
    pi = 1
    for b in word:
        pi *= b
    g = gcd(A1, C1)
    N, h = A1 // g, C1 // g
    if L % 2 == 0:
        z = Fr(pi, C1)
        R = k * h * h - N * N
        if R == 0:
            return True
        e = Fr(D1, h)
        s = 2 * z * N / (g * R) - e / g
        # full matrix with rational s
        A, B, C, D = A1 * s + B1, A1 * s, C1 * s + D1, C1 * s
        assert A * A - k * C * C == z * z
        om = (N, h)
        om2 = mul(om, om, k)
        assert (A, C) == (z * om2[0] / R, z * om2[1] / R)
        A6, B6, C6, D6 = mat(word[:-1])
        wl, wl1 = word[-1], word[-2]
        n6 = A6 * A6 - k * C6 * C6
        A5, _, C5, _ = mat(word[:-2])
        n5 = A5 * A5 - k * C5 * C5
        eps = g - e
        assert eps == Fr(D6, h)
        assert wl * wl * n6 == e * g * R * s + z * z
        assert wl1 * wl1 * (-n5) == eps * g * R * (s + 1) - z * z
        delta = pi * s
    else:
        z = Fr(H * pi, A1)
        R = N * N - k * h * h
        if R == 0:
            return True
        Lam = A1 * A1 - k * C1 * C1
        s = Fr(2 * u * H) * z * C1 / Lam - Fr(B1, A1)
        A, B, C, D = A1 * s + B1, A1 * s, C1 * s + D1, C1 * s
        assert k * C * C - A * A == u * z * z
        assert A == 2 * k * z * h * N / (H * R)
        assert C == z * (N * N + k * h * h) / (H * R)
        delta = pi * s
    if s <= 0:
        return True
    E = A * D + B * C
    G = 2 * B * D
    t = G / delta
    assert k * C * (C * t + 2 * D) == A * (A * t + 2 * B), 'rad'
    Hl = 2 * A * C
    q = Hl * t / (E + delta)
    assert 2 * (N * N + k * h * h) / R == q + 2, 'trace'
    if L % 2 == 0:
        assert t == 2 * g * N * s / z and q == 4 * N * N / R
    else:
        assert t == 2 * H * C1 * s / z and q == 4 * k * h * h / R
    return True


rng = random.Random(1)
cnt = 0
for L in range(4, 13):
    for _ in range(400):
        check(L, rng)
        cnt += 1
print('identity checks passed:', cnt)

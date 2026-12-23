"""H4 folded-word factors. Exact integer arithmetic only.

Word: prefix b_1..b_n (n = L-1), final pre-tail digit t = b_L, tail q.
(A B; C D) = (1 0; 1 1) M_{b_1} ... M_{b_n},  M_w = (w w; 1 0).
F = tA + 2B, G = tC + 2D, q = 2 t^2 A C / (tE + 2BD), E = AD + BC.
I = gcd(A,C), J = gcd(F,G), (b,d) = (A,C)/I, (f,g) = (F,G)/J,
R = gcd(b,g), T = gcd(d,f), X = b/R, Y = d/T, U = f/T, V = g/R.
a^2/k = AF/(CG) = XU/(YV) in lowest terms.
"""
from math import gcd, isqrt
from functools import lru_cache
import sympy


def mat(prefix):
    A, B, C, D = 1, 0, 1, 1
    for x in prefix:
        A, B, C, D = A * x + B, A * x, C * x + D, C * x
    return A, B, C, D


@lru_cache(maxsize=1 << 20)
def fac(n):
    return tuple(sorted(sympy.factorint(n).items()))


def merge(*fs):
    out = {}
    for f, e in fs:
        for p, k in f:
            out[p] = out.get(p, 0) + e * k
    return out


def divisors_from(fd):
    ds = [1]
    for p, k in fd.items():
        nd = []
        pk = 1
        for _ in range(k + 1):
            nd.extend(d * pk for d in ds)
            pk *= p
        ds = nd
    return ds


def minimal_a(fd):
    a = 1
    for p, k in fd.items():
        a *= p ** ((k + 1) // 2)
    return a


def analyse(prefix, t, A=None, B=None, C=None, D=None):
    if A is None:
        A, B, C, D = mat(prefix)
    F = t * A + 2 * B
    G = t * C + 2 * D
    E = A * D + B * C
    W = t * E + 2 * B * D
    num = 2 * t * t * A * C
    if num % W:
        return None
    q = num // W
    if q <= t:
        return None
    I = gcd(A, C)
    J = gcd(F, G)
    b, d, f, g = A // I, C // I, F // J, G // J
    R = gcd(b, g)
    T = gcd(d, f)
    X, Y, U, V = b // R, d // T, f // T, g // R
    return dict(q=q, A=A, B=B, C=C, D=D, F=F, G=G, I=I, J=J, R=R, T=T,
                X=X, Y=Y, U=U, V=V)


def tails(prefix):
    """All t >= b_n with integral q > t (Mapika divisor enumeration)."""
    n = len(prefix)
    A, B, C, D = mat(prefix)
    Ap, Bp, Cp, Dp = mat(prefix[:-1])
    bn = prefix[-1]
    E = A * D + B * C
    G0 = 2 * B * D
    H = 2 * A * C
    # H*G0^2 = 2AC * 4 B^2 D^2, B = bn*Ap, D = bn*Cp
    fd = merge((fac(2), 3), (fac(A), 1), (fac(C), 1), (fac(bn), 4),
               (fac(Ap), 2), (fac(Cp), 2))
    tmin = max(bn, G0 // (H - E) + 1) if H > E else None
    out = []
    if tmin is None:
        return out
    Wmin = tmin * E + G0
    for W in divisors_from(fd):
        if W < Wmin or (W - G0) % E:
            continue
        t = (W - G0) // E
        r = analyse(prefix, t, A, B, C, D)
        if r:
            out.append((t, r))
    return out


def divisors_upto(fd, bound):
    items = sorted(fd.items(), reverse=True)
    out = []

    def rec(i, d):
        if i == len(items):
            out.append(d)
            return
        p, k = items[i]
        for _ in range(k + 1):
            rec(i + 1, d)
            d *= p
            if d > bound:
                break

    rec(0, 1)
    return out


def tails_window(prefix):
    """All t with integral q > t AND t < gcd(t,2) * P * b1 (b1+1) / I  (J-window, Lemma C5).
    Every rational terminal word that could carry an integer radicand lies here."""
    A, B, C, D = mat(prefix)
    Ap, Bp, Cp, Dp = mat(prefix[:-1])
    bn = prefix[-1]
    b1 = prefix[0]
    P = 1
    for x in prefix:
        P *= x
    I = gcd(A, C)
    E = A * D + B * C
    G0 = 2 * B * D
    H = 2 * A * C
    tmax = (2 * P * b1 * (b1 + 1)) // I + 1
    fd = merge((fac(2), 3), (fac(A), 1), (fac(C), 1), (fac(bn), 4),
               (fac(Ap), 2), (fac(Cp), 2))
    tmin = max(bn, G0 // (H - E) + 1)
    out = []
    Wmin = tmin * E + G0
    for W in divisors_upto(fd, tmax * E + G0):
        if W < Wmin or (W - G0) % E:
            continue
        t = (W - G0) // E
        r = analyse(prefix, t, A, B, C, D)
        if r:
            out.append((t, r))
    return out


def radicand_test(r):
    """Return (a0, ok) where ok means an integer radicand exists (a0 < x_1)."""
    X, U, Y, V = r['X'], r['U'], r['Y'], r['V']
    fd = merge((fac(X), 1), (fac(U), 1)) if X * U > 1 else {}
    a0 = minimal_a(fd)
    ok = a0 * a0 * Y * V < (a0 + 1) ** 2 * X * U
    return a0, ok

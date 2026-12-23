import sys
from math import gcd
from fractions import Fraction as Fr
import sympy
# H4: folded-word complementary factors.
# (A B;C D) = (1 0;1 1) M_{b1}...M_{b_{L-1}}, t=b_L; F=tA+2B, G=tC+2D
# q F G = (q+4) t^2 A C ; k/a^2 = C G/(A F)
# I=content(A,C), J=content(F,G); (b,d)=(A,C)/I, (f,g)=(F,G)/J; R=gcd(b,g), T=gcd(d,f)
# b=R X, d=T Y, f=T U, g=R V. Conjecture (L>=5): max(X,U) > b_1^2  (weak: or max(Y,V) >= (b1+1)^2)


def mat(prefix):
    A, B, C, D = 1, 0, 1, 1
    for x in prefix:
        A, B, C, D = A * x + B, A * x, C * x + D, C * x
    return A, B, C, D


def analyse(prefix, t):
    A, B, C, D = mat(prefix)
    F = t * A + 2 * B
    G = t * C + 2 * D
    num = 4 * t * t * A * C
    den = F * G - t * t * A * C
    if den <= 0 or num % den:
        return None
    q = num // den
    if q <= t:
        return None
    I = gcd(A, C); J = gcd(F, G)
    b, d, f, g = A // I, C // I, F // J, G // J
    R = gcd(b, g); T = gcd(d, f)
    X, Y, U, V = b // R, d // T, f // T, g // R
    ka2 = Fr(C * G, A * F)
    return dict(q=q, X=X, Y=Y, U=U, V=V, R=R, T=T, ka2=ka2)


def tails(prefix):
    """all t>=prefix[-1] with integral q>t, via divisor enumeration"""
    A, B, C, D = mat(prefix)
    # q = 4t^2AC/(FG - t^2AC); FG - t^2AC = 2t(AD+BC) + 4BD
    E = A * D + B * C; G0 = 2 * B * D
    # q = 2 t^2 A C / (t E + G0); W = tE+G0 | 2AC G0^2
    H = 2 * A * C
    out = []
    for W in sympy.divisors(H * G0 * G0):
        W = int(W)
        if W <= G0 or (W - G0) % E:
            continue
        t = (W - G0) // E
        if t < prefix[-1]:
            continue
        r = analyse(prefix, t)
        if r:
            out.append((t, r))
    return out


if __name__ == '__main__':
    # verify the quoted examples
    for pre, t in [((8, 8, 15), 50), ((7, 9, 9, 10), 132)]:
        print(pre, t, analyse(pre, t))
    L = int(sys.argv[1]); CAP = int(sys.argv[2])
    cnt = 0; bad = []; worst = None
    def rec(prefix):
        global cnt, worst
        if len(prefix) == L - 1:
            for t, r in tails(prefix):
                cnt += 1
                b1 = prefix[0]
                ratio = Fr(max(r['X'], r['U']), b1 * b1)
                if worst is None or ratio < worst[0]:
                    worst = (ratio, prefix, t, r)
                if max(r['X'], r['U']) <= b1 * b1:
                    weak = max(r['Y'], r['V']) >= (b1 + 1) ** 2
                    bad.append((prefix, t, r['q'], r['X'], r['U'], r['Y'], r['V'], 'weak-ok' if weak else 'WEAK-FAIL'))
            return
        lo = prefix[-1] if prefix else 1
        for x in range(lo, CAP + 1):
            rec(prefix + [x])
    rec([])
    print('L', L, 'cap', CAP, 'solutions', cnt, 'violations', len(bad))
    for x in bad[:20]:
        print(x)
    print('worst', worst)

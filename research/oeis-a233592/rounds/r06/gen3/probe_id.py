"""Test rational identities and lattice claims for lambda."""
from fractions import Fraction
import math

def sqfree_split(n):
    n = abs(n)
    c, u, p = 1, n, 2
    while p * p <= u:
        if u % p == 0:
            e = 0
            while u % p == 0:
                u //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2:
                u *= p
        p += 1 if p == 2 else 2
    if u > 1:
        pass
    return c, u

def isqrt(n):
    return int(math.isqrt(n))

def forward(q, c, u, j, steps=8):
    P, Q, R = 0, j, 1
    states = [(P, Q, R)]
    digits = []
    for _ in range(steps):
        if R < 0:
            P, Q, R = -P, -Q, -R
        b = (P + isqrt(Q * Q * u)) // R
        digits.append(b)
        if 2 * P == b * R and Q * Q * u == P * P + b * R * R:
            states.append(("HIT", b))
            break
        if b > q + 5:
            states.append(("ESC", b))
            break
        F = b * R - P
        den = Q * Q * u - F * F
        if den == 0:
            states.append(("ZERO", b))
            break
        nP, nQ, nR = b * R * F, b * R * Q, den
        g = math.gcd(math.gcd(abs(nP), abs(nQ)), abs(nR))
        P, Q, R = nP // g, nQ // g, nR // g
        states.append((P, Q, R))
    return digits, states

def lam_Y(q, c, P, Q, R):
    Y = Fraction(2 * Q, R * c)
    X = Fraction(P, R) - Y * q / 2
    lam = 2 * X / Y + q
    return lam, Y

def check_identity(qmax=40, steps=6):
    fails = 0
    checked = 0
    lattice_fail = []
    sumpos_fail = []
    delta_pattern = []
    # also record (j*lambda) denominator
    jlam_den_gt1 = []
    examples = []
    for q in range(2, qmax + 1):
        N = q * (q + 4)
        c, u = sqfree_split(N)
        if u == 1 or c > 25:
            continue
        S2 = q * (q + 4)
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            digits, states = forward(q, c, u, j, steps=steps)
            lams, Ys = [], []
            for st in states:
                if not isinstance(st, tuple) or len(st) != 3:
                    break
                P, Q, R = st
                if Q == 0:
                    break
                lam, Y = lam_Y(q, c, P, Q, R)
                lams.append(lam)
                Ys.append(Y)
            if len(lams) < 3:
                continue
            # identity (lam_i + lam_{i+1})(lam_{i+1}+lam_{i+2}) == b_{i+1} (S2 - lam_{i+1}^2)
            for i in range(len(lams) - 2):
                if i + 1 >= len(digits):
                    break
                b = digits[i + 1]
                lhs = (lams[i] + lams[i + 1]) * (lams[i + 1] + lams[i + 2])
                rhs = b * (S2 - lams[i + 1] ** 2)
                checked += 1
                if lhs != rhs:
                    fails += 1
                    if fails <= 3:
                        print("FAIL", q, j, i, lhs, rhs)
            # Y identity
            for i in range(min(len(lams) - 1, len(digits))):
                if lams[i] + lams[i + 1] == 0:
                    continue
                pred = 2 * digits[i] / (lams[i] + lams[i + 1])
                if pred != Ys[i]:
                    fails += 1
                    print("YFAIL", q, j, i, pred, Ys[i])
            # lattice: j*lam integer?
            for i, lam in enumerate(lams):
                jl = j * lam
                if jl.denominator != 1:
                    jlam_den_gt1.append((q, c, u, j, i, str(lam), jl.denominator))
                    break
            if len(examples) < 3 and len(lams) >= 4:
                examples.append({
                    "q": q, "c": c, "u": u, "j": j,
                    "digits": digits[:6],
                    "lam": [str(x) for x in lams[:6]],
                    "Y": [str(y) for y in Ys[:6]],
                    "jlam_den": [ (j * x).denominator for x in lams[:6]],
                })
    # summarize lattice failures
    print("identity_checks", checked, "fails", fails)
    print("lattice_breaks", len(jlam_den_gt1))
    print("lattice_ex", jlam_den_gt1[:6])
    print("examples", examples)

if __name__ == "__main__":
    check_identity()

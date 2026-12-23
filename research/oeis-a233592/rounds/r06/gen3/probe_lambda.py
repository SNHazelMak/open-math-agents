"""Exact probes for global lemmas on Blazys orbits of sqrt(k).

x_0 = sqrt(k), b = floor(x), x <- b/(x-b).
For a candidate tail q with q(q+4) = c^2 u, k = j^2 u, write
x = X + Y * alpha, alpha = (q + S)/2, S^2 = q(q+4),
lambda = 2X/Y + q  (so x = (Y/2)(S + lambda) when the identity holds).
"""
from fractions import Fraction
import math

def sqfree_split(n):
    """Return (c, u) with n = c^2 * u, u squarefree, c > 0."""
    n = abs(n)
    c = 1
    u = n
    p = 2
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
        if p > 3 and p % 2 == 0:
            p += 1
    return c, u

def candidates(qmax, cmax=None):
    out = []
    for q in range(2, qmax + 1):
        N = q * (q + 4)
        c, u = sqfree_split(N)
        if u == 1:
            continue
        if cmax is not None and c > cmax:
            continue
        for j in range(1, c):
            if (j * q) % c == 0:
                continue  # good / integral ratio, already proved
            out.append((q, c, u, j))
    return out

def orbit_lambda(q, c, u, j, steps=12):
    """Forward orbit of j*sqrt(u) in the alpha-basis of this q.
    Returns list of dicts, or None if a digit exceeds q (escape) with the prefix.
    """
    S2 = q * (q + 4)
    # x = (P + Q sqrt(u)) / R
    P, Q, R = 0, j, 1
    rows = []
    hit = None
    for i in range(steps):
        # floor via integer square root of Q^2 u
        disc = Q * Q * u
        root = int(math.isqrt(disc))
        # (P + root) // R  is floor if R > 0
        if R < 0:
            P, Q, R = -P, -Q, -R
        num = P + root
        b = num // R
        # exact fixed-point test: x^2 = b(x+1) iff 2P = b R and Q^2 u = P^2 + b R^2
        if 2 * P == b * R and Q * Q * u == P * P + b * R * R:
            hit = (i, b)
            rows.append((i, b, P, Q, R, "HIT"))
            break
        if b > q:
            rows.append((i, b, P, Q, R, "ESC"))
            break
        # next: x' = b R (b R - P + Q sqrt u) / (Q^2 u - (P - b R)^2)
        F = b * R - P
        den = Q * Q * u - F * F
        if den <= 0:
            rows.append((i, b, P, Q, R, "DEN"))
            break
        nP = b * R * F
        nQ = b * R * Q
        nR = den
        g = math.gcd(math.gcd(abs(nP), abs(nQ)), abs(nR))
        P, Q, R = nP // g, nQ // g, nR // g
        rows.append((i, b, P, Q, R, "ok"))
    return rows, hit

def lambda_of(q, c, u, P, Q, R):
    """lambda = 2X/Y + q where x = X + Y alpha, alpha = (q + c sqrt(u))/2.
    x = (P + Q sqrt u)/R = X + Y (q + c sqrt u)/2
      = X + Y q/2 + Y c sqrt(u)/2
    so Q/R = Y c / 2, Y = 2 Q / (R c)
    P/R = X + Y q/2, X = P/R - Y q/2
    lambda = 2X/Y + q = 2(P/R)/Y - q + q = 2(P/R)/Y
    """
    if Q == 0:
        return None
    Y = Fraction(2 * Q, R * c)
    # lambda = 2X/Y + q, X = P/R - Y*q/2
    X = Fraction(P, R) - Y * q / 2
    lam = 2 * X / Y + q
    return lam, Y, X

def analyze(qmax=80, steps=8, cmax=40):
    mono_fail = []
    den_drop = []  # prime of c leaves denominator of Y
    yden_persist_fail = []
    lam_den_new_prime = []
    hits_late = []
    n = 0
    max_depth = 0
    examples = []
    for q, c, u, j in candidates(qmax, cmax=cmax):
        n += 1
        rows, hit = orbit_lambda(q, c, u, j, steps=steps)
        if hit and hit[0] >= 3:
            hits_late.append((q, c, u, j, hit))
        lams = []
        Ys = []
        for i, b, P, Q, R, tag in rows:
            if tag == "ESC" and i == 0:
                break
            if Q == 0:
                break
            got = lambda_of(q, c, u, P, Q, R)
            if got is None:
                break
            lam, Y, X = got
            lams.append(lam)
            Ys.append(Y)
            if tag in ("ESC", "HIT", "DEN"):
                break
        if len(lams) >= 2:
            for a, b_ in zip(lams, lams[1:]):
                if b_ < a:
                    mono_fail.append((q, c, u, j, [str(x) for x in lams[:6]]))
                    break
        # denominator persistence of Y against odd primes of c not dividing 2j
        if Ys:
            den0 = Ys[0].denominator
            # primes
            def odd_primes(m):
                m = abs(m)
                ps = []
                p = 3
                while p * p <= m:
                    if m % p == 0:
                        ps.append(p)
                        while m % p == 0:
                            m //= p
                    p += 2
                if m > 2:
                    ps.append(m)
                return ps
            for p in odd_primes(c):
                if (2 * j) % p == 0:
                    continue
                # p divides den(Y_0)? Y_0 = 2j/(1*c), yes if p|c and p doesn't divide 2j
                survived = all(Ys[t].denominator % p == 0 for t in range(len(Ys)))
                if not survived:
                    yden_persist_fail.append((p, q, c, u, j, len(Ys), str(Ys[0]), str(Ys[-1])))
                    break
        if len(rows) - 1 > max_depth:
            max_depth = len(rows) - 1
        if len(examples) < 5 and len(lams) >= 3:
            examples.append((q, c, u, j, [str(x) for x in lams], [str(y) for y in Ys], rows[-1][5]))
    return {
        "n": n,
        "max_depth_seen": max_depth,
        "mono_fail": len(mono_fail),
        "mono_fail_ex": mono_fail[:8],
        "yden_persist_fail": len(yden_persist_fail),
        "yden_ex": yden_persist_fail[:8],
        "hits_late": hits_late[:5],
        "examples": examples,
    }

if __name__ == "__main__":
    import json
    r = analyze(60, steps=10, cmax=30)
    print(json.dumps(r, indent=2))

"""Backward-orbit rho values for Blazys fixed points alpha_q.

Depth 1: x = (t/q) alpha, rho = q/t.
Depth 2: rho = t(2t-q) / (U (q(t+1)-t^2)), legal iff t > alpha/2 and
          1 <= U < 2t/(S+q-2t).
Search whether rho = 2 occurs at depth >= 2, and record max reduced depth.
"""
from fractions import Fraction as F
from math import isqrt
import sys

def S2(q):
    return q * (q + 4)

def legal_U_bound_num(q, t):
    """Return True if t > alpha/2, and the rational upper bound numerator data.
    U < 2t / (q + S - 2t). Compare squares to avoid floats.
    alpha/2 = (q+S)/4, t > alpha/2 iff 4t > q+S iff (4t-q)^2 > S^2 = q(q+4)
    and 4t > q.
    """
    if 4 * t <= q:
        return False, None
    # (4t - q)^2 > q(q+4)
    if (4 * t - q) ** 2 <= q * (q + 4):
        return False, None
    # bound: U < 2t / (q + S - 2t). Let D = q - 2t < 0, denom = S + D.
    # U_max candidates: largest integer U >= 1 with U^2 (S + (q-2t))^2 < (2t)^2
    # i.e. (2t - U(q-2t wait)
    # U < 2t/(S + q - 2t) iff U (S + q - 2t) < 2t
    # iff U(q-2t) + 2t < U S   if we move... better square both sides since both positive.
    # Need S + q - 2t > 0 which is true if t < alpha, yes.
    return True, None

def max_U(q, t):
    """Largest integer U >= 1 with U < 2t/(S+q-2t), or 0 if none.
    Condition: U(S + q - 2t) < 2t.
    Let gap = q - 2t (negative or small). Square:
    U^2 (S^2 + 2 S (q-2t) + (q-2t)^2) < 4 t^2 is wrong because of the S term.
    Equivalent: 2t - U(q-2t) > U S > 0, square:
    (2t - U(q - 2t))^2 > U^2 q(q+4)
    and 2t - U(q-2t) > 0.
    """
    if (4 * t - q) ** 2 <= q * (q + 4) or 4 * t <= q:
        return 0
    # binary search U
    lo, hi = 1, t  # U < t as proved when t <= q-1
    best = 0
    disc = q * (q + 4)
    while lo <= hi:
        U = (lo + hi) // 2
        # 2t - U(q-2t) = 2t - U q + 2 U t = 2t(1+U) - U q
        left = 2 * t * (1 + U) - U * q
        if left <= 0:
            hi = U - 1
            continue
        if left * left > U * U * disc:
            best = U
            lo = U + 1
        else:
            hi = U - 1
    return best

def rho2(q, t, U):
    den = q * (t + 1) - t * t
    return F(t * (2 * t - q), U * den)

def search(qmax):
    hits = []
    max_depth_seen = {q: 1 for q in range(1, qmax + 1)}
    # depth-2 rho=2 hits
    for q in range(1, qmax + 1):
        for t in range(1, q):
            mu = max_U(q, t)
            if mu < 1:
                continue
            max_depth_seen[q] = max(max_depth_seen[q], 2)
            for U in range(1, mu + 1):
                r = rho2(q, t, U)
                if r == 2:
                    hits.append((q, t, U, str(r)))
                if r == 1:
                    hits.append(("rho1", q, t, U))
    return hits, max_depth_seen

if __name__ == "__main__":
    qmax = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    hits, md = search(qmax)
    print("rho=2 or rho=1 hits at depth 2:", len(hits))
    for h in hits[:40]:
        print(h)
    depths = {}
    for q, d in md.items():
        depths[d] = depths.get(d, 0) + 1
    print("depth counts", depths)
    # how often max_U >= 1
    n2 = sum(1 for d in md.values() if d >= 2)
    print("q with depth>=2", n2, "of", qmax)

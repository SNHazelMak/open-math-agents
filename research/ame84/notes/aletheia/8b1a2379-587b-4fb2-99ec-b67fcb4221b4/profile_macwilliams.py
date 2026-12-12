"""Lemma 4 (per-point distance profile in the 512 branch) and its MacWilliams consequence, exact.

Hypotheses: (S) for (8,4) and H_d3 (no two support words at distance 1 or 2).
For x in C let r_x = number of words at distance 3 from x ("twins").  Claim:
   A(x) = (1, 0, 0, r, 70-5r, 112+10r, 112-10r, 176+5r, 41-r),   r = r_x.
Proof sketch (exact, reproduced symbolically below): for G subset of sites, N(G) = #{y in C agreeing with
x outside G} = 2*4^{|G|-4} if |G| >= 4 (index-2 strength 4), 1 + [G is a twin set of x] if |G| = 3
(two words agreeing on 5 sites differ only on G; at most one other by the 4-set fibre count), and 1 if
|G| <= 2 (H_d3).  Moebius inversion a(F) = sum_{G subset F} (-1)^{|F-G|} N(G) gives the number of y
with difference set exactly F.

Generic version checked on real supports for small (n, d): N(G) = 2 d^{|G|-m} (|G| >= m),
1 + [twin] (|G| = m-1), 1 (|G| <= m-2, assuming no partners at distance <= m-2).
Run: python profile_macwilliams.py
"""
from fractions import Fraction
from itertools import combinations
from math import comb

import sympy as sp

import ame512_core as core


def profile_formula(n, m, d, r):
    """Distance distribution from a point with r twins (generic n=2m), as sympy expressions."""
    A = []
    for k in range(n + 1):
        a0 = 0
        for g in range(k + 1):
            if g >= m:
                Ng = 2 * sp.Integer(d) ** (g - m)
            else:
                Ng = 1
            a0 += (-1) ** (k - g) * comb(k, g) * Ng
        # each twin (m-1)-set D contained in a k-set F adds (-1)^{k-(m-1)} to a(F); there are
        # comb(n-(m-1), k-(m-1)) k-sets containing a given D
        tw = (-1) ** (k - (m - 1)) * comb(n - (m - 1), k - (m - 1)) * r if k >= m - 1 else 0
        A.append(sp.expand(comb(n, k) * a0 + tw))
    return A


def kraw(q, n, j, i):
    return sum((-1) ** s * (q - 1) ** (j - s) * comb(i, s) * comb(n - i, j - s) for s in range(j + 1))


def check_on_supports(supports, n, d, label):
    m = n // 2
    checked = skipped = 0
    for C in supports:
        Cs = list(C)
        bad = any(0 < core.hamming(a, b, n, d) <= m - 2 for a, b in combinations(Cs, 2))
        if bad:
            skipped += 1
            continue
        for x in Cs:
            dist = [0] * (n + 1)
            for y in Cs:
                dist[core.hamming(x, y, n, d)] += 1
            r = dist[m - 1] if m >= 2 else 0
            pred = [int(v.subs(sp.Symbol("r"), r)) for v in profile_formula(n, m, d, sp.Symbol("r"))]
            assert dist == pred, (label, dist, pred)
        checked += 1
    print("[%s] per-point profile formula verified on %d supports (%d skipped: distance <= m-2 present)"
          % (label, checked, skipped))


def main():
    r = sp.Symbol("r")
    A = profile_formula(8, 4, 4, r)
    print("(8,4) per-point distance profile A_0..A_8 =", A)
    assert A == [1, 0, 0, r, 70 - 5 * r, 112 + 10 * r, 112 - 10 * r, 176 + 5 * r, 41 - r]
    assert sp.expand(sum(A)) == 512
    # MacWilliams with average twin number rbar
    B = [sp.expand(sum(A[i] * kraw(4, 8, j, i) for i in range(9)) / 512) for j in range(9)]
    print("dual distribution B_0..B_8 (in rbar) =", B)
    assert B[0] == 1 and all(B[j] == 0 for j in range(1, 5)), "strength-4 consistency"
    bounds = [sp.solve(sp.Eq(B[j], 0), r) for j in range(5, 9)]
    print("B_j = 0 at rbar =", bounds)
    ub = min(s[0] for s, j in zip(bounds, range(5, 9)) if sp.diff(B[j], r) < 0)
    print("MacWilliams (B_j >= 0) => mean twin number rbar <= %s" % ub)
    assert ub == sp.Rational(14, 3)
    # twin classes: Lemma 3 gives exactly 8 twin pairs per class -> classes = 512*rbar/2/8 = 32*rbar
    print("=> number of twin classes <= floor(32*14/3) =", sp.floor(32 * ub), "(matches the board's 149)")
    # small-case validation of the generic formula
    import ame512_sat as sat
    check_on_supports(sat.enumerate_supports(4, 4, normalize=True, limit=500), 4, 4, "(4,4) first 500")
    check_on_supports(sat.enumerate_supports(6, 2, normalize=False), 6, 2, "(6,2) all")
    check_on_supports(sat.enumerate_supports(4, 2, normalize=False), 4, 2, "(4,2) all")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

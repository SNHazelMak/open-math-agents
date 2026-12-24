"""L4 (claudeopus55, round 1): two-replica marginal of the mixed (-i,-i,+i) family.

COMPUTER-ASSISTED EXACT (rational arithmetic, fractions.Fraction).

For a unit psi put g(S) = Tr((rho (x) conj(rho)) F_S) = Tr(rho_S rho_S^T), S subset of
[8], F_S = swap of two replicas on the sites S.  These are the values of the
three-replica mixed functional Tr((rho (x) rho (x) conj(rho)) P) on P = F_S(1,3) (x) I_(2).

Constraints of the tested scope (proved in proof_claudeopus55_r1.md, Sec. 4):
  (a) g(S) = 4^-|S| for |S| <= 4 (flatness of every set of size <= 4);
  (b) g([8]) = |psi^T psi|^2 = 0 (sector: conj(psi) lies in ker(T - i), orthogonal to psi);
  (c) g(pi S) = g(S) (T is real orthogonal);
  (d) 0 <= g(S) <= Tr(rho_S^2) = 4^(|S|-8) for |S| >= 4 (Cauchy-Schwarz and purity);
  (e) for every sign vector eps in {+1,-1}^8:
          sum_S prod_{s in S} eps_s g(S) >= 0,
      i.e. Tr((rho (x) conj rho) (x)_s (I + eps_s F)) >= 0: complete positivity of the
      mixed functional on the commutative site-local algebra (x)_s C[S_2].
Checked: the explicit rational point
      g(S) = 4^-|S| (|S| <= 4), 0 (|S| = 5), 1/64 (|S| = 6), 1/32 (|S| = 7), g([8]) = 0
satisfies (a)-(e) exactly.  Also checked: the "real-type" values
g(S) = 4^-min(|S|, 8-|S|) for 5 <= |S| <= 7 violate (e) once (b) holds, so (b) is not
vacuous in this family.
"""
from fractions import Fraction
from itertools import combinations, product

PI = {0: 4, 4: 2, 2: 6, 6: 0, 1: 3, 3: 7, 7: 5, 5: 1}
ALL = frozenset(range(8))
SUBSETS = [frozenset(c) for k in range(9) for c in combinations(range(8), k)]
FREE = {5: Fraction(0), 6: Fraction(1, 64), 7: Fraction(1, 32), 8: Fraction(0)}


def g(S):
    k = len(S)
    return Fraction(1, 4 ** k) if k <= 4 else FREE[k]


def real_type(S):
    k = len(S)
    return Fraction(0) if k == 8 else Fraction(1, 4 ** min(k, 8 - k))


def row(eps, f):
    total = Fraction(0)
    for S in SUBSETS:
        sgn = 1
        for s in S:
            sgn *= eps[s]
        total += sgn * f(S)
    return total


def main():
    for S in SUBSETS:
        k = len(S)
        if k <= 4:
            assert g(S) == Fraction(1, 4 ** k)
        else:
            assert 0 <= g(S) <= Fraction(1, 4 ** (8 - k))
        assert g(frozenset(PI[s] for s in S)) == g(S)
    assert g(ALL) == 0
    by_m = {}
    for eps in product((1, -1), repeat=8):
        val = row(eps, g)
        assert val >= 0, (eps, val)
        assert by_m.setdefault(eps.count(-1), val) == val
    print("explicit point satisfies (a)-(e) exactly; row values (depend only on the number m of minus signs):")
    for m in range(9):
        print(f"  m={m}: {by_m[m]}")
    rt = {m: row((-1,) * m + (1,) * (8 - m), real_type) for m in range(9)}
    print("real-type values with g([8]) = 0, rows by m:", {m: str(v) for m, v in rt.items()})
    assert rt[6] < 0


if __name__ == "__main__":
    main()

# Lop2 — verifier report 1

**Verdict: correct.** I checked every step and found no fatal or serious gap. Some
inferences are terse, and the claim is weaker than the round brief ("odd class
<=2 complete"). Claim 3 only excludes class-two members from orbits of period
at most 4. The author says this openly.

## Step-by-step check

* §1 setup: an abelian P, or a central C_p not in Φ, yields an involution in A.
  So S ≤ F, d ≥ 2 and r ≥ 1. The central shifts E = Hom(V,S) are automorphisms
  because S ≤ F. They form an elementary group of dimension dr that commutes with
  Inn. The inner group I by M has dimension a−r because M∩Z = S. Also
  I∩E ⊆ {φ : φ|_U = 0}, which gives (1).
* D = Z^1(W,L): the map x ↦ x f(x̄) is multiplicative under right conjugation and
  bijective (L ≤ F). Composition adds cocycles. D fixes M and F pointwise. It
  commutes with I (α c_m α^{-1} = c_{α(m)}) and with E (φ kills L). Next,
  L ⊆ B by the coboundary c_l, and B∩F ⊆ C_F(F)∩Ω_1∩C(M) = K^U = L. The
  inclusion–exclusion for IDE_0 gives exactly (2).
* §2 (3): the coinduced embedding, Q^W ≅ H^1 (long exact sequence with
  H^1(W,R^r) = 0), and the entries of D_0 lying in J are all correct.
  (4): (ker D)^⊥ = im D^T holds for the Frobenius pairing. The lifted determinant
  has lowest term X_i^{r(p−1)} because off-diagonal or error terms have degree
  ≥ p. Lowest terms are multiplicative, so a nonconstant divisor would have to
  divide both X_1^N and X_2^N, which is impossible. This is correct, including
  the padded-row case (h < r gives det = 0).
* §3 involution lemma: σ(u)(z) = (−1)^l u(z^{-1}) reverses T and acts as −1 on
  the fixed line. I checked (z^{-1}−1)^{l−1} = (−1)^{l−1}z^{−(l−1)}(z−1)^{l−1}. The
  presentation ⟨Y,x | y^x = Ty, x^q = y_0 ∈ Y^T⟩ is respected, and θ² = 1 ≠ θ.
  ε = 0 when d = 2, t = 1: conjugates of y commute with y, so Y = ⟨y^P⟩ is
  elementary and P = Y⟨x⟩. This is correct.
* c < p ⇒ J^{p−1}L = 0 (weight-p commutators). For the power condition, polarise
  (p−1)! (invertible) to get J^{p−1} = R·span{(w−1)^{p−1}} + J^p. Nakayama then
  gives J^{p−1}L = 0. Regular groups satisfy the condition because
  ⟨k,x⟩' ≤ K is elementary. The case split t = 0 / t = 1, d ≥ 3 / t = 1, d = 2 /
  t ≥ 2 gives a(A) ≥ a+1 in every case. Correct.
* Drop: t = 0 by (1). δ ≤ r−h by (2), then (3) gives (5). The c ≥ p+1 argument is
  correct: inflation is injective, rank N_x|K^H > 0, (6) holds, and the d+1
  vectors are independent modulo K∩P' (evaluate on the mixed e_1/e_2 tuple first,
  then on constant tuples). This contradicts rank Ω_1(P/P') ≤ d.
* §4: a ≤ d+r and a(A) ≥ dr. The cyclic-centre exclusion is correct: exp(P/Z) | q,
  q | C(q,2), the hyperbolic decomposition holds, y_i has q-th power trivial
  because β(y_i, w_i) = 0, and the lifts can be adjusted. Telescoping:
  dr/(d+r) ≥ 2−4/(d+r) ⇔ (d−2)(r−2) ≥ 0, with d+r ≥ a ≥ p²−1. For n ≤ 4 the
  product is (3/2)(8/9)³ = 256/243 > 1.

## Findings

1. (fixable, expository) In (5) and in §4, "a_min ≥ δ(p^d−1)" uses the unstated
   r ≥ δ, which follows from r−h ≥ δ and h ≥ 0. Writing out
   a_min = a_i − δ ≥ r + δ(p^d−2) ≥ δ(p^d−1) would help.
2. (cosmetic) In the proof of (4), the inclusion X_i^{p−1}R^r ⊆ L^⊥ uses that
   multiplication is self-adjoint for the pairing. This is implicit.
3. (cosmetic) The power-condition paragraph says these powers "span J^{p−1}
   modulo J^p". They span it as an R-module (or as a vector space modulo J^p
   after polarisation). As written it is fine.
4. (scope, not an error) Claim 3 does not settle the brief's target (all odd
   class-≤2 members). Long orbits with one class-two member and a later drop at
   class ≥ p+1 remain open, as the author states. The Lean signature is a
   proposal only and is unchecked. It matches claim 3 for 1 ≤ n ≤ 4.
5. (cosmetic) Small-group evidence never exercises the drop branch. Neither the
   author's runs nor mine found any rank drop with odd Aut. The drop assertions
   are therefore tested only through the module lemma (my random module tests),
   not on actual groups.

## Independent computations (GAP 4.16.1, my own code, `Lop2_v1_*.g/.out`)

* `Lop2_v1_lib.g`: an independent exact p-rank via centralizer recursion. It
  agreed with brute force over all subgroup classes for every group of order 3^3,
  3^4, 3^5 and 5^4, and for 30 groups of order 3^6, with bad = 0
  (`Lop2_v1_a_rankcheck.out`). For every P with |Aut P| odd, the library checks:
  * P is nonabelian, S ≤ Φ, and P has no normal elementary abelian subgroup with
    cyclic quotient.
  * class 2 ⇒ r ≥ 2 and a ≤ d+r.
  * a ≤ log_p|P| − 2.
  * c < p, regular, or the power condition ⇒ a(Aut) > a; c = p ⇒ no drop.
  * On a drop: c ≥ p+1, k ≥ r+δ(p^d−1), and the fractional bound.
* Results: 0 violations everywhere.
  * 3^2..3^6: 30 odd-Aut groups, all grow, 26 of them of class ≥ 3 with the power
    condition.
  * 5^2..5^5 and 7^2..7^4: one odd-Aut group, which grows.
  * 3^7 ids 1–400: 88 odd-Aut groups, all grow, no drops.
  * 3^7 class-two ids 6001–: every case checked grows, with a(A) ≥ 9 > 4 = a
    (`Lop2_v1_g.out`).
  * Longer runs `c` (6001–7000) and `f` (9001–9310) were stopped by the time
    limit; any lines printed are in their `.out` files.
* `Lop2_v1_d.g`: random submodules L of F_p[C_p^m]^s for (p,m) = (3,1), (3,2),
  (3,3), (5,2). About 1,100 modules in total; h was computed from the full cocycle
  relations. (3) was never violated. Whenever J^{p−1}L = 0 (about 90 modules),
  h > r (m ≥ 2) or h ≥ r (m = 1), as (4) requires. There are many h < r modules,
  and all satisfy (3).
* The screen's mutant (SmallGroup(729,467): 3 → 8) agrees with my run.


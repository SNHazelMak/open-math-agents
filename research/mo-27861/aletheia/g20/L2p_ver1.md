# L2p — verifier report 1

**Verdict: correct.** No fatal or serious problems. Only fixable presentation points and cosmetic remarks are listed below.

## Step-by-step audit

* **§1 reduction.**
  * No member of the orbit is cyclic. The predecessor of a cyclic member is abelian, and a noncyclic abelian 2-group has a nonabelian Aut group. In the all-cyclic case, |Aut C_{2^k}| = 2^{k-1}.
  * Lemma (3) holds for every noncyclic 2-group H. I checked it myself:
    * A central α commutes with each shift x ↦ xφ(xL), so α fixes t.
    * Hence f kills central involutions and maps Ω_j Z into Ω_{j-1} Z.
    * The displacement of α² is f² · (f∘f), which halves the exponent. Induction then gives the bound.
    * (3) agrees with the verified P3 (1).
  * Centre exponents are monotone and periodic, hence constant.
  * Then exp Z(A) = E and exp Z(Aut A) = E. Applying (3) at A forces both quantities in (1) to be ≥ E, which contradicts (1). This is valid.
* **§2 decomposition.**
  * The symplectic splitting into planes C_m², with m | E, is standard. I checked the zero radical, the maximal-order pairing and the orthogonal subtraction.
  * The relation-collection argument (|Z||V| = |P|) justifies the "preserve relations ⇒ automorphism" step.
  * For the order-3 substitution u ↦ v, v ↦ (uv)^{-1}, I checked by hand:
    * (uv)^n = t·t·t = t, using [v,u]^{n(n-1)/2} = t since n is even;
    * [v,(uv)^{-1}] = [u,v];
    * σ³ = 1 and σ ≠ 1.
  * E = 2: within a plane, 3 or 1 of the nonzero vectors have lifts squaring to t. Multiplying by a lift with square t from another plane kills the "1" case when there are several planes. So P ≅ D8, and Aut(D8) ≅ D8 is fixed.
* **§3 equality case.**
  * Some basis lift x has f(x) of order E, because f(Z) is proper and Z is cyclic.
  * Half shear: the extra factor is [x,y]^{(E/2)·m(m−1)/2}. It is trivial because E(m−1)/4 is an integer.
  * Mixing planes: nc ≡ mab (mod E) gives n | mb. Then (w x^k)^n = z^{E/2} = t, and the new pair meets the §2 hypotheses.
  * m = 2: f(g) = z^s gives f(f(g)) = f(g)^{2a}. So the displacement of α² lies in Z⁴, which contradicts ord α² = E/2.
  * Normalisation: the coefficient 1 + (E/2)c(m−1) is odd. The word count m²E = |P| gives (2).
* **§4 family.**
  * Parametrisation: (x^a y^b)^E = x^{aE(1−bE(E−1)/2)}. Using E | c, this gives d ≡ 1 + Eb/2 (mod m). The count is (mE/2)·m·m.
  * λ is a valid automorphism: a = 1+m, c = mE/2 ≡ 0 (mod E), d = 1. It has order E by the 2-adic valuation computation for 4 | m.
  * The abelianisation upper bound follows from the four identities:
    * S has order ≤ 2;
    * R_{1+Eb} dies;
    * T_b = T_{−b} and T_{even} dies, so each T_b has order ≤ 2;
    * the R-part factors through (Z/E)^×.
  * The lower bound comes from A → Aut(Z) ≅ (Z/E)^×. For E ≥ 4, max(2, E/4) < E.

## Independent computations (GAP 4.16.1, this directory)

* `L2p_ver1_a.g/.out` (**VER A PASS**):
  * Independently coded sweep of all 2-groups of order ≤ 256 with nonabelian class 2 and cyclic centre: 37 groups, of which 12 have a 2-group Aut.
  * The family models M(E,m) were built from the fp presentation (2) via EpimorphismPGroup and identified by IdGroup.
  * Results:
    * E = 2 gives only [8,3], with Aut ≅ [8,3].
    * (1) holds for every candidate.
    * exp Z(A) = E exactly for [64,28], [128,130], [256,499], which are M(4,4), M(8,4), M(16,4).
    * |A| and exp(A/A') agree with the formulas on all family members, including the m = 2 controls.
    * The non-family candidates [64,18], [128,842], [256,6539] all drop the centre exponent.
  * These counts match the author's (37 / 12 / 3 equality).
* `L2p_ver1_b.g/.out` (**VER B PASS**):
  * Checked M(E,m) for all 4 ≤ E ≤ 128 and 2 ≤ m ≤ min(E,64) with m²E ≤ 2^13. That is 19 models, including m = E = 16 and E = 128.
  * Each model has |A| = m³E/2 and exp(A/A') = max(2, E/4).
  * exp Z(A) = E exactly when m ≥ 4, and exp Z(A) = E/2 when m = 2.
* `L2p_ver1_c.g/.out` (**VER C PASS**):
  * Built the explicit maps R_u, S, T_b and λ for (E,m) ∈ {(4,2),(4,4),(8,2),(8,4),(8,8),(16,4),(16,8),(16,16),(32,4)}, using the right-to-left composition convention.
  * All maps are bijective automorphisms.
  * All four §4 identities hold for every b and c.
  * ⟨R_u, S, T_b⟩ = Aut(P), of order m³E/2.
  * For m ≥ 4, λ is central of order E.
* `L2p_ver1_d.g/.out` (**VER D PASS**): lemma (3), in the form exp Z(Aut H) | gcd(exp Z(H), exp H/H'), holds for all 2661 noncyclic 2-groups of order ≤ 128.
* The author's screen and mutant outputs were inspected. Screen PASS; the mutant (strict inequality) is rejected by [64,28], which my sweep confirms.

## Findings

1. **(fixable, minor)** The Lean reduction in §1 cites `NilReduction.autPrimary`. In `Skeleton.lean` this lemma has the section hypotheses `[Group.IsNilpotent G] [Group.IsNilpotent (MulAut G)]`. Without them the statement is false (Aut(C2²) = S3). These hypotheses must be supplied from `levelNil` at levels i and i+1. The text implies this but should say it explicitly.
2. **(fixable, minor)** In §3, "half shear": when m < E, the map y ↦ y x^{E/2} is a central automorphism, not a shear modulo Z. The argument is unaffected, since only fixing Z and the equivariance are used.
3. **(cosmetic)** In §4, "even parameter" step: the congruence (1+Ej/2)b ≡ j only needs to hold mod m/2. Solving it mod m is stronger and still possible, so this is harmless.
4. **(cosmetic)** In §1, the lemma "Aut of a noncyclic abelian 2-group is nonabelian" is only sketched ("opposite shears"). It is standard and correct.
5. **(cosmetic)** The claim is a strict strengthening of verified O2. O2 requires the hypothesis at every member; L2p needs a single member. This is not trivial or known in the repo.

No counterexample was found. The local statement was verified exhaustively up to order 256, and on the family up to order 8192.

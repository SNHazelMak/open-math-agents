# Loc2 (rev): independent verification (ver2)

**Verdict: CORRECT.** I found nothing fatal or serious. The revision fixes every ver1 problem:

- Equation (2) now gives the correct eigenspaces.
- The order-4 argument now uses V₋.
- The scope is limited to σ- or θ-stable lattices.
- The lattice-averaging step is now spelled out.

Assertion 3 is new: a centreless D_{2p} lies in every positive iterate. It is elementary, and I checked every step.

## Checks I ran (g21)

| File | Result |
|---|---|
| `Loc2_ver2_lie.py` / `.out` | **Independent rebuild from the rev's compact table only.** It uses the y-basis and the Levi action defined on generators, extended recursively. h, e and f are derivations of N (0 failures). Full Jacobi on all 41-dimensional triples: 0 failures. ad h is diagonal with integer weights. θ = exp(ad e)·exp(−ad f)·exp(ad e) reproduces (1) exactly and is a Lie automorphism (0 failures). θ⁴ = I and θ² ≠ I. The σ-eigenspaces are exactly table (2): 24 minus, 14 + 3 plus. θ(y5) = y5. The θ matrix and the structure constants are **integral in the y-basis**, so a θ-stable lattice exists at p = 5 even without averaging. Further: rank ad = 40, the centre is spanned by y5, and dim [M,M] = 41. The compact table also agrees entry by entry with ver1's Sato transcription, using y_{33+r} = x_{33+r}/r. |
| `Loc2_ver2_der.py` / `.out` | Weight-zero derivations, computed modulo two primes (10⁶+3 and 998244353). There are 177 unknowns, rank 173, so dim Der₀ = 4 = dim ad(M₀). Derivations of nonzero weight are inner by the standard [ad h, D] = wD argument. Hence **Der = ad**, which confirms the claim independently of `Loc2_v5_der.py`. |
| `Loc2_ver2_mech2.g` / `.out` (GAP) | Mechanism test of step 3 on real uniform quotients of a scaled Heisenberg lattice, U/U^{p^i}, for p = 3, 5 and i = 2, 3 (orders p⁶ and p⁹). σ has order 2 and t(g) = g·z^{λ(g)} has order p. Both are bijective, σtσ = t⁻¹, and z is central. |
| `Loc2_ver2_mech_tower.out` (GAP) | For p = 3, i = 2: the actual Aut and Aut² towers via AutSucc have order 8503056 and contain a centreless D₆. Neither is isomorphic to G. Level 3 was killed at the 900 s limit. |
| Screener `Loc2_s2_*` | Real pass: dim Der = 40 on an independently sourced algebra, dihedral witnesses at p = 3, 5, 7, 11, and AutSucc towers on sections. The mutant, which requires a *normal* D, is correctly rejected. |

## Proof audit

- **Lattice existence.** A = Σθ^jA₀ is a full lattice, is θ-stable, and satisfies [A,A] ⊆ p^{−m}A. Then L = p^sA with s ≥ m+1 gives [L,L] ⊆ pL. This is valid for every odd p.
- **Assertion 1.**
  - |G_i| = p^{41i}, by the uniform correspondence.
  - C = L ∩ ℚ_p x5 is saturated, so the central image has order p^i and |Inn G_i| ≤ p^{40i}.
  - The induction gives |Aut G_i| ≤ |Aut G_k| · |Inn G_i| · |ker ρ_{i,i−k}|, and |ker ρ_{i,i−k}| ≤ p^{1681k}.
  - The index bound uses GSJZ Props 2.4/2.6 and 3.3/Cor 3.4, which need only H¹(M,M) = 0; ver1 checked this against the paper. Der = ad is now confirmed twice.
- **Assertion 2.** Take a ∈ (L ∩ V₋) \ pL, which exists because L ∩ V₋ is saturated. Then σa − a = −2a ∉ pL, so σ̄ is nontrivial already on G₁ = L/pL. Since θ⁴ = 1, θ̄ has order exactly 4.
- **Assertion 3.**
  - Using L/pL ≅ U/U^p as groups, which holds because brackets lie in pL, λ is a homomorphism with λσ̄ = −λ.
  - z = exp(p^{i−1}c) is central of order p and is σ-fixed, since σ fixes x5.
  - λ(z) = 0. For i ≥ 2 this is because z ∈ G^p. For i = 1 it is because c ∈ V₊.
  - So t is an automorphism of order p, and σ̄tσ̄ = t⁻¹ is a direct computation.
  - The resulting D_{2p} is centreless for odd p. Since D ∩ Z(H) ≤ Z(D) = 1, conjugation embeds D into Aut H.
  - By induction, every Aut^n(G_i) with n ≥ 1 contains D_{2p}. A p-group cannot contain D_{2p}, so Aut^n(G_i) ≇ G_i. All steps are correct.
- **Relevance.**
  - The central shifts g ↦ g·f(ḡ) are automorphisms, because G^{p^{i−1}} ⊆ G^p is central for uniform U.
  - This gives |Aut G_i| ≥ 2p^{1681} and hence the threshold i ≥ 42. This is correct.
  - The general lemma — a p-group with an involution in Aut inverting an element of order p is on no cycle — is correct.

## Findings

1. **COSMETIC.** In "Persistence", "λ(z) = 0 since p is odd" gives the wrong reason. The actual reason is z ∈ G_i^p for i ≥ 2, and z's lift lies in V₊ for i = 1.
2. **COSMETIC.** Assertion 1 is essentially GSJZ's theorem, transferred to arbitrary full uniform lattices. Its proof is a citation-level sketch, which is adequate given ver1's check of the paper. The new content is assertions 2–3, and their scope is stated honestly: σ-stable lattices only, and MO 27861 is not settled.
3. **COSMETIC.** The persistence principle (centreless subgroups survive Aut) is already used in the project, as the "centreless skip". So assertion 3 is a clean application of that principle rather than a new technique. Its value lies in excluding the |Aut| < |G| seed family.
4. **COSMETIC.** I did not rerun the class-two BCH table in "Computational checks" (p, s, levels, orders). It is corroborated independently by the screener's s1 and s2 quotient checks and by my GAP mechanism test.

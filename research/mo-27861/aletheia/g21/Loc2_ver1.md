# Loc2 — independent verification (ver1)

**Verdict: FIXABLE.** No finding is fatal. The two main conclusions still hold:

1. |Aut G_{p,i}| / |G_{p,i}| → 0.
2. Aut G_{p,i} contains an element of order 4, for i ≥ 1 and odd p, when the lattices are θ-stable.

Equation (2) and the proof step that depends on it are false and must be repaired. The Relevance section also overclaims.

## Checks I ran (all files in g21)

| File | What it checks | Result |
|---|---|---|
| Sato paper (J-STAGE scan) | Visual, entry-by-entry comparison of Sato's tables with the author's `SatoBrackets` in Loc2_check1.g. | All 104 bracket entries, s0/s1/s2 and the irreducible decomposition match. Scan deleted after the check. |
| Loc2_v1_lie.py/.out | Exact rational arithmetic on the transcribed table. | Jacobi failures 0. rank ad = 40, so dim Z = 1 (spanned by x5). [M,M] = M. θ is a Lie homomorphism, θ⁴ = 1, θ²\|_s = 1. **θ²\|_N = −1 is false: θ(x5) = x5.** θ has denominators {1, 2, 5}. |
| Loc2_v2_lattice.py/.out | Eigenspaces of θ² and the averaged lattice. | θ² = +1 on x5–x8, x17–x21, x34–x38 (the odd-dimensional sl2 irreducibles, 14 dims). θ² = −1 on x1–x4, x9–x16, x22–x33 (24 dims). For p = 3, 5, 7, A = Σ_j θ^j(A0) is θ-stable, closed under the bracket, and p·A is uniform. |
| Loc2_v3_weyl.g/.out | The author's own `WeylAction` in GAP. | Same eigenspace lists as above; θ(x5) = x5. |
| Loc2_v4_rerun_check3.out | Rerun of the author's check3. | Reproduces Liehom, maphom, injective, fourth-power and square-nontrivial, all true. |
| Loc2_v5_der.py/.out | Derivation space over F_q, q = 1000003, 287 unknowns. | Rank 247, so **dim Der = 40 = dim ad(M)**. This agrees with Sato's Der = ad. |
| Screener (Loc2_s1_*) | Order of θ on actual quotients. | θ has order 4 on the real quotients at p = 3 (i ≤ 3) and p = 5, 7 (i ≤ 2). The mutant (order 8) is rejected. |

I also checked GSJZ (arXiv 1406.5772):

- Props 2.4/2.6 and Prop 3.3/Cor 3.4 give |Aut(U_i) : Inn(U_i)| ≤ D for any uniform U whose Lie algebra L(U) has only inner derivations.
- |Inn U_i| ≤ p^{40i}, because Z(L) is a pure rank-1 sublattice.
- Together these give claim (1) for every uniform lattice, not only for GSJZ's lattice p²(M0⊗Z_p).

## Findings

1. **SERIOUS (fixable): equation (2) "θ²|_N = −1" is false.**
   - θ² acts as (−1)^{(highest weight)} on each sl2-irreducible. It is +1 on the 14-dimensional odd-dimensional part, which includes the centre x5, and −1 on the 24-dimensional even-dimensional part. The rational, Weyl-in-GAP and pickle checks all confirm this.
   - The final proof paragraph says that if θ̄² = 1 then "a ≡ −a mod p^iL for every a ∈ L∩N". That rests on the false premise.
   - Fix: let V₋ be the (−1)-eigenspace of θ². Then L∩V₋ is a nonzero pure sublattice. Take a ∈ L∩V₋ \ pL. If θ̄_i² = 1, then 2a ∈ p^iL. Since p is odd, a ∈ p^iL ⊆ pL, a contradiction. Together with θ⁴ = 1, θ̄_i has order exactly 4.
   - The text also says Loc2_check3.g "verifies (2)". It does not: check3 only checks that θ⁴ = 1 and θ² ≠ 1.

2. **SERIOUS (overclaim, must be removed or proved).** The Relevance section and the surrounding remarks say that retaining Sato's semisimple part makes a pro-p Aut "impossible", and they call the finite Weyl automorphism "unavoidable". Only the constructed θ-stable lattices are treated.
   - θ is not integral on Sato's basis at p = 5, because its matrix has denominator 5. It also need not stabilise GSJZ's own lattice p²(M0⊗Z_p).
   - For a lattice that is not θ-stable, the stabiliser in Aut(M)(Q_p) could be pro-p, so nothing is proved for such lattices.
   - Restate the result as: "there exist θ-stable uniform lattices L_p (for every odd p) whose quotients satisfy (1) and (2)".

3. **FIXABLE (scope of the cycle conclusion).** "Not members of an odd-prime cycle" follows only in the sense of the Loc premise: in an orbit where every member is a p-group, Aut G must be a p-group, and it is not.
   - It does not exclude G_{p,i} from mixed orbits that contain non-p-group members. That would need, for example, the O5/D1 nilpotency arguments together with a proof that Aut G_{p,i} is not nilpotent.
   - State this dependence explicitly.

4. **FIXABLE (lattice existence details).** The averaging construction A = Σ θ^j(A0), followed by scaling by p^s so that [L,L] ⊆ 2pL, is correct. I checked it computationally for p = 3, 5, 7.
   - The general argument needs a single line: θ has finite order, so the sum is a lattice, θ-stable, and closed under the bracket; scaling then preserves θ-stability.
   - The paper should state this explicitly, including that the denominators 2 and 5 are harmless after averaging.

5. **COSMETIC.** For i = 1, G_{p,1} is elementary abelian of rank 41, so Aut = GL_41(p). That case is trivial and is not evidence for the construction.

6. **COSMETIC.** The citation numbering is slightly off:
   - The index bound D comes from GSJZ Prop 3.3/Cor 3.4. Their main results are labelled Prop 3.1/Lemma 3.2 in the arXiv version.
   - I did not locate Sato's "Proposition 10" as numbered. The content (Der = ad, centre of dimension 1) is independently confirmed: dim Der = 40 mod q, and rank ad = 40.

7. **COSMETIC.** The author honestly reports that AutomorphismGroupPGroup failed in check2. The order-4 evidence on real quotients comes from the screener, not the author. Cite it.

## Summary

The mathematics survives with a corrected eigenspace argument and a narrowed claim (θ-stable lattices only). Claim (1) holds via GSJZ. Claim (2) holds with the V₋ fix. It is independently confirmed on actual quotients for p = 3, 5, 7.

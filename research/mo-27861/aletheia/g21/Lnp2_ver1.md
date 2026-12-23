# Lnp2 — independent verification (ver1)

Claim (Lnp2_gen.md): there is no nondirect periodic T_Q-orbit (NDL, in the sense of U2/g19) over a base Q of nilpotency class two.

**Verdict: correct.** The written proof (§1–§3) is complete and self-contained. I checked it by hand line by line, and found no gap that affects the theorem. The computational sections are supplementary only, and some of them depend on N3/Lnc. All of the author's checks and the screen re-run cleanly. My own GAP checks found no violation of any claimed property.

## Proof audit

1. **§1 local lemma.**
   - r_B(h) is the index of the h-fixed part of N/C. It is unchanged under h ↦ h⁻¹.
   - An active t exists: otherwise g fixes s([x,y]) for all x, y, so g stabilises s(Q').
   - Strict inequality: assume equality. Then k = j⁻¹a ∈ F and h(k) = kc. So t commutes with k modulo the relevant centre, and [t,a] = [t,j] ∈ J. This contradicts hypothesis (1), C_{N/J}(FJ/J) ≤ F/J.
   - Upper bound: [t,j] = h([s(x), h⁻¹(j)j⁻¹]) depends only on the displacement d_{h⁻¹}(j). So the number of values is at most r_J(h⁻¹) = r_J(h).
   - Verdict: correct.
2. **§2 successor coordinates.**
   - The section q ↦ (q, φ_q) exists at level 2. It lifts Z(Q) centrally.
   - ψ_q is well defined because the relevant α kills Q'.
   - J⁺ is normal in N⁺ and J⁺ ≤ F⁺.
   - Characterisation (3), u ∈ F⁺ ⇔ u fixes s(Q'), is correct, and a_y ∈ F⁺.
   - Z(N⁺) ≤ Z(P⁺): b_u is a homomorphism into the abelian Z(N), so it kills Q'.
   - Hypothesis (1) at the output: the normaliser-mod-J⁺ argument is correct, given Z(N) ≤ Z(P) at the input.
   - Consequently Z(N_i) ≤ Z(P_i) for i ≥ 3, and (1) holds for i ≥ 4 (counting from the first level of the orbit).
   - Verdict: correct.
3. **§3 monotone invariant.**
   - b_{i+1}(g) = r_{N_i}(g), using c_m = c_{m'} ⇔ m ≡ m' (mod C).
   - The lemma gives b_i < b_{i+1} for every nondirect level i ≥ 4.
   - Periodicity, up to isomorphism over Q, bounds |N_i|. This contradicts unbounded strict growth.
   - Verdict: correct.
4. **A direct cover has a direct successor.** c_{s(q)} commutes with R(P), since b ∈ Z(N) ≤ Z(P). So an NDL cannot become direct and return. This is consistent with the U2 definition, where no P_j is direct. Verdict: correct.
5. **Robustness.** Periodicity is used only to bound |N_i|. The argument therefore also rules out Aut(Q)-twisted returns, which is slightly stronger than claimed.
6. **Relevance.** "Any remaining NDL has base of class ≥ 3" follows directly from U2(C2) plus this theorem. Correct.

## Findings

1. *(cosmetic)* Level indexing: "(1) holds from the fourth level" counts from an arbitrary starting level of the orbit. Because the orbit is periodic, any start works. It would be cleaner to say "after three steps along the orbit".
2. *(cosmetic/fixable)* Computational checks 5 and 7 rely on N3 and Lnc coordinates, so they are not independent of earlier claims. They are not used in the proof and should be labelled as illustrations only. I spot-checked their counts against the outputs and they match.
3. *(cosmetic)* The author's positive control (check3) exercises the local inequality only with J = 1. There the bound reads 1 ≤ 1 < 64, which is a degenerate case. This is weak evidence for the inequality with nontrivial J. The proof does not need it, but a nontrivial-J example would make the control more informative.
4. *(cosmetic)* The Lean-interface paragraph is informal. It is acceptable as a roadmap but is not checked.
5. *(remark)* Hypothesis (1) is genuinely necessary. In my negative control, normal J ≤ F failing (1) violated strictness in 91,710 of 190,276 tests. So the lemma cannot be stated without (1), and the proof correctly derives (1) along the orbit.

No fatal or serious findings.

## Independent GAP checks (files Lnp2_v*.g/.out, library Lnp2_vlib.g)

| Run | Scope | Result |
|---|---|---|
| author check1, 3, 5, 6, 7 | as written | all PASS; check3 re-run gives identical output |
| screen / mutant | as supplied | SELFTEST OK, SCREEN PASS; mutant fails as intended |
| v1a | SmallGroups of order 32 with a nonabelian class-2 quotient: all complements; all J (good/bad); successor built and checked for Z(N⁺) ≤ Z(P⁺), s⁺(Q') central, J⁺ ≤ F⁺ normal, (1) at output, (3) elementwise, rank identity | 296 inputs, all pass. No movers, so the inequality tests are vacuous. All outputs direct. |
| v1b, v1c, v1d | orders 64, 24/48/72/96, 243 (partial, 900 s limit) | no violations |
| v2 | 192 random central-shear actions over D8, Q8 and the order-27 groups | 13 inputs with movers, but none had a J satisfying (1), so 0 nonvacuous tests; no violations. Negative control as in Finding 5. |
| v3, v4 | central twist over D8/Q8: P 128, successor T 4096 (N⁺ 512, J⁺ 4, F⁺ 256) | all §2 properties hold at the output. The stabiliser of s⁺(Q') in R(T) has index 1, so the next level is direct, as the theorem predicts. |
| v5 | 250 random shears on D8×D8, D8×Q8, Q8×Q8, 32#49, 32#50 | 62 inputs with a good J, 0 with movers; pass |
| v6 | check3 extended: all normal J ≤ F satisfying (1); g, its powers and inverse, and products with inner automorphisms | see addendum |

Caveat: in small cases, movers and a J satisfying (1) almost never occur together. Only the author's example (with J = 1) gives a nonvacuous test of inequality (2). This is expected, since the theorem forces orbits to become direct quickly. The real evidence for (2) is the hand proof, which I found correct.

## Addendum: v6
v6 was killed by the 900 s time limit. It printed only SELFTEST OK before NormalSubgroups/enumeration on the check3 group finished, so it neither confirms nor refutes anything. The check3 re-run itself passes. This does not affect the verdict, which rests on the hand-checked proof.


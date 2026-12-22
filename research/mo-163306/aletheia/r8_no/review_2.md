# Review of r8_no/draft_2.md (round 8, NO track, verifier = opus)

**Verdict: no_proof.** The draft explicitly claims only partial results. It proposes no witness and does not claim the main result. The mechanical screen found no failure. The reading check found no false statement among Lemmas 1–28. The issues below are presentation gaps and limits on coverage.

## Mechanical screen (STEP 0, done before reading the prose)

All runs used GAP 4.16.1 started from `research\mo-163306`, with `timeout 600`. Outputs are in `aletheia\r8_no\vrun2\`. The benign unbound-`Candidate` syntax warning from `evolve/evaluate.g` was filtered out before comparing.

| script | re-run result | vs committed `.out` |
|---|---|---|
| axes.g | complete | identical |
| common.g | complete | identical |
| faithful.g | complete | identical |
| index2.g | complete | identical |
| lifts.g | complete | identical |
| models.g | complete | identical |
| pairs.g | complete | identical |
| powers.g | complete | identical |
| screen.g | complete | identical |
| threshold.g | complete | identical |
| trivial.g | complete ("trivial complete") | identical (orders 16–512 counts, active control `[1,0,1,0,0,1,1,1,0,0,0,0]`) |
| local.g | "local complete", no assertion failure | order-512 line differs: the internal wall-clock cap fired after 2153 of 2618 IDs on the heavily loaded machine (counts `[4225,2039,19,0,12,46,3,4]` vs committed `[7465,2042,22,0,12,49,3,4]`). Orders ≤256 are identical. This is truncation, not a failure, and the draft itself warns that "reaching a driver's wall-clock cutoff is not a successful reproduction of its full totals". |

**Evaluator.** No `.g` file in `r8_no` defines `Candidate()`, and the draft proposes no witness, so `evolve/evaluate.ps1` has nothing to score.

**Independent lemma test** (`vrun2\vtest_r8b.g`, written by the verifier, CPU cap 280 s). It enumerates SmallGroups of orders 16, 32 and 64 completely and order 128 for IDs 1–2165 (of 2328). The cap stopped it before order 256. For each group it builds Case-2 markings: N is the preimage of an index-4 subgroup with P/N ≅ C2², M has index 4 with cyclic quotient, MN = P, and M and N are nonabelian. At most 6 markings are taken per group. Tests and totals:

* Lemma 20, on groups of class ≤3:
  * L20_collect checks the collection formula (xy)^r = x^r y^r c^C(r,2) [c,x]^C(r,3) [c,y]^(C(r,2)+2C(r,3)) for r = 2, 4, 8, 16: 107,472 checks.
  * When exp C | e/2, it checks L20_e, L20_2e, L20_sqcomm, L20_te (t^e central), L20_gt2 ((xy²)^k ≡ x^k mod Z(P)) and L20_sqnocorr: 25,020 each.
  * L20_Ssub (S_{2e} is a subgroup): 2,085.
* Theorem 21: bimultiplicativity and [x^k,w] = [x,w]^k when exp C | e/4: 156 each.
* Lemma 22: L22_Lstar ([HF : F[D,M]] ≤ 2) 4,020; L22_2a, L22_1plusx and L22_Av 12,060 each; exterior-involution parity, membership in M and centrality 47,688 each; the square formula (gt²)² ≡ t⁴[t,g]² mod F 23,264.
* **FAILS: [] (no failures).**
* The witness-guarded hypotheses of Lemma 26, Theorem 25 and the H^k = (D')^k identity of Theorem 21 (d(H) = d(F) = 2, J ≤ Φ(H), the [H,M] ≤ Φ(H) and [F,N] ≤ Φ(F) guards, and central k-th powers on both lines) were **never triggered** in the enumerated range, so those statements have no mechanical test here. This matches the draft's own coverage disclaimers.

There is no mechanical failure, so the verdict is not "wrong" on mechanical grounds.

## Reading check

Every numbered statement was checked line by line.

* **Lemma 1 and Case-2 reduction.** Correct. The minimum-order argument for MN < P is correct. As before, it uses the count-subtraction comparisons between overgroups of N.
* **Part I, Lemmas 2–5 and Theorem 6 (trivial action excluded).** I re-derived d(M) versus d(N), the n-root bijection counts and the uniqueness of the direction. Correct.
* **Parts II–V, Lemmas 7–19.** Unchanged from draft_1. review_1 checked them and I re-read the statements: no new issue. Proposition 19 remains a conditional transfer statement, correctly labelled as such.
* **Lemma 20.** Correct: the collection formula and its 2-adic valuations, the fact that S_r is a subgroup only from r = 2e (the image argument forces s = a² ∈ t²D with s^e = 1 and (sp)^e = p^e), the index comparison of generated roots (2 versus ≥4) giving m ≤ e/2, and the central k-th powers of the lifts g and gt².
* **Theorem 21.** Correct. With exp C | e/4, [x^k,w] = [x,w]^k is bimultiplicative. This gives H^k = (D')^k = F^k and X^k = F^k = A_v^k ≠ 1, so descent applies. For class 2, e = 2 is impossible by Lemma 20 (the least exterior order would be ≤1) and e ≥ 4 descends. Hence every witness has class ≥3.
* **Lemma 22.** Correct: δ_v² = −2δ_v, 2a_v ∈ L_v, [T : L_*] ≤ 2 with L_* = F[D,M]/F, u²F = 4tF + 2a_v, and the centrality claim. The descent by Ω₁ stays in the branch, because the new H/J is a quotient of the old one (this uses Theorem 13 and the global exclusions; see issue 4).
* **Theorem 23.** Correct in both cases: L_* = T forces |T| = 4 and then |A_y/F| ≤ 2, and L_* = 2T is handled by the commutator computation modulo 4T.
* **Lemma 24.** Correct. The transvection argument gives [H,M] ≤ J, and by transport [F,N] ≤ K_0. Also c_v² ∈ HK_0, K_0 ≤ S_v ≤ Z_0⟨c_v²⟩, and q is linear.
* **Theorem 25.** Correct: W_H, W_F ≤ L = W_H⟨f⁴⟩. In the common-W case, W(A_v) = L. In the index-2 case, H/W_H ≅ C4², O = Ω₁ is common, and the involutions of S_v lie in F. The conclusion is [H:J] ≥ 8 and [A_v:F] ≥ 4.
* **Lemma 26.** Correct. The rank-two quotient keeps the nontrivial action on H/Φ(H).
* **Theorem 27.** Correct.
  * Common involution: the (e/4)-power descent applies.
  * B_0 ∩ K_0 = 1: then F ≅ H ≅ C_e × C_2, D centralises F, and t acts through β. An odd h-coordinate of some [d,x] forces β ≡ 3 mod 4.
    * For e ≥ 16, the fourth-power comparison gives the contradiction.
    * For e = 8, the norm 1+β+β²+β³ ≡ 0 mod 8 gives [d,t⁴] = 1. Then [d,u]² = 1 and c_y² ∈ K_0H[2], so S_y has cyclic squares, which contradicts C4² ≤ S_y.
* **Corollary 28.** Correct, with one terse step (issue 1).
  * |F| ≥ 32: then |HF| = |F||T| ≥ 256, and D ≠ HF by Lemma 26, so |D| ≥ 512.
  * |F| = 16: then |J| = 2 and |T| = 8. F/J is not cyclic by Theorem 27, so J ≤ K_0. If D/HF were cyclic, the derived group of N/K_0 would be cyclic.
  * Either way |P| = 16|D| ≥ 8192.

## Issues

1. **(minor) Corollary 28, case |F| = 16, sentence "If D/HF were cyclic then N/K_0 would be generated by a central subgroup and at most two elements … hence would have cyclic derived group".** "Central subgroup plus two generators implies cyclic derived group" needs N/K_0 to have class ≤2, i.e. [F,N] ≤ K_0 (and that HF/K_0 is central in N/K_0). Both follow from Lemma 26 ([HF,N] ≤ K_0, which contains [F,N] ≤ K_0), since F = N' ≤ HF. The text does state this immediately before, but it does not spell out that class 2 gives [⟨a,Z⟩,⟨b,Z⟩] = ⟨[a,b]⟩. Add one sentence.
2. **(minor) Theorems 23, 25, 27 and Corollary 28: dependence on earlier rounds.** The rank-two results use the earlier global exclusions |M'| ≥ 16 (round 6), M' not cyclic and J ≠ 1 (round 5), and C_P(N) = Z(N). They are cited by part, not by the exact step where each is used (for example "J ≠ 1" in Corollary 28 and "M' not cyclic" in Theorem 27, case B_0 ∩ K_0 = 1). Cite them at the step.
3. **(minor) Theorem 21, scope.** The class-3 statement needs exp C | e/4 and central k-th powers. These hypotheses are not shown to survive the descent to (N, D, φ(D)), so only "class ≤2 is impossible" is unconditional. The draft says so correctly. It should not be advertised as more than that in the summary ("class at least three" is right; anything about class 3 is conditional).
4. **(minor) Lemma 22, descent by Ω₁.** Staying in the branch (rank-two H, faithful action, d(H) = 2) relies implicitly on Theorem 13 and the round-5/6 exclusions applied to the smaller witness. The argument is valid because H/J of the quotient is a quotient of the old H/J, but this should be written out.
5. **(minor) Checks and limits / mechanical coverage.** The verifier's independent test and the generator's scripts never reach the full witness guards of Lemma 24, Lemma 26, Theorem 25 or Theorem 27 (no simultaneous marking with d(H) = d(F) = 2 and the [H,M] ≤ Φ(H), [F,N] ≤ Φ(F) guards). These steps are supported only by local models (`pairs.g`, `axes.g`) and by the written proof. The draft states this honestly. It is recorded here so that later rounds do not count those scripts as tests of the full statements.
6. **(minor, reproducibility) local.g.** Its order-512 totals depend on the wall-clock cap. Under load the re-run visited 2153 of 2618 IDs. The driver should print the number of IDs visited, or use a CPU-time cap, so that the totals can be reproduced.

No issue reaches major severity, and no statement was found to be false.

## proved_partial (checked and found correct)

Lemma 1 (Case-2 reduction and descent); Lemmas 2–5 and Theorem 6 (trivial action excluded); Lemmas 7–10 and Theorem 11; Lemma 12 and Theorem 13; Lemma 14 and Theorem 15; Lemmas 16–17 and Theorem 18 (M' ≠ N'); Proposition 19 (as a conditional statement); Lemma 20 and Theorem 21 (class ≤2 excluded); Lemma 22 and Theorem 23; Lemma 24 and Theorem 25; Lemma 26 and Theorem 27; Corollary 28 (d(H) = 2 forces |P| ≥ 8192).

## What is missing

The faithful branch with d(H) ≥ 3, and the residual d(H) = 2 case: |P| ≥ 8192, [H:J] ≥ 8 with H/J noncyclic, [A_v:F] ≥ 4, and Φ(H), Φ(F) unequal and noncyclic. Neither the full disproof nor a witness is claimed.

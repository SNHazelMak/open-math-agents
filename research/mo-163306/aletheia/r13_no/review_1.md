# Review 1 of r13_no/draft_1.md (verifier, round 13, NO track)

**Verdict: major.** No mechanical failure was found, and no lemma was shown to be false. The draft does not claim the main result: it claims neither a disproof nor |P| ≥ 16384. Its partial claims are conditional on r11 Theorem 18. Many of the exclusion steps rest on "applies unchanged" imports of r9/r11 proofs outside their original hypotheses, and these imports are not re-proved. Several of the order-8192 exclusions are therefore not yet established at verification standard.

## Mechanical screen

1. **Generator scripts.** I re-ran all 16 `.g` scripts in `r13_no` with the GAP 4.16.1 runtime. Each output went to `r13_no/verify/<name>.out`, with stderr to `<name>.err`.
   - Every `.err` file is empty.
   - Every `.out` file is byte-identical to the generator's `.out`, with one exception: `local.out`. Its order-128 row reached 940 groups instead of 962 before the script's internal 145 s wall-clock cutoff, because the machine was under load. The run reported zero failures. The scripts call `Error()` on any failure.
   - The `aut.g` output agrees with Lemma 4's use of it:
     - SmallGroup(16,11) and (16,12) give `[[32,8,false],[32,4,true]]`.
     - SmallGroup(16,13) has no 2-subgroup B of Aut(H) with B' = Inn(H).
   - Every numerical claim in the draft's §14 table matches the re-run.
2. **Evaluator.** No file in `r13_no` defines `Candidate()`, so `evaluate.ps1` had nothing to run on. The draft proposes no witness.
3. **New verifier scripts.** These are in `r13_no/verify/`.
   - **`vlemma4.g`** screens the every-witness group-theoretic content of Lemma 4. It runs over every SmallGroup of order 32–256 whose derived subgroup H is nonabelian of order 16 with d(H) ≥ 3, and checks four things:
     - IdGroup(H) ∈ {11, 12}, so SG(16,13) never occurs as a derived subgroup;
     - the image of the group in Aut(H) has order 32;
     - Z(H) ≤ [H, group];
     - |Z(H)| = 4.

     **Result: 150 groups, 0 failures.** By order 128 the screen had found 14 groups; the full sweep through order 256 found 150. The IDs seen were 11 (90 times) and 12 (60 times), and 13 never occurred.
   - **`vlemmas.g`** screens the general identities of Lemma 1. It runs over every Case-2 configuration (P, N, M) with M ≅ N, P/N ≅ C2², P/M ≅ C4, MN = P, and |P : M∩N| = 16. Tests:
     - t1: D' ≤ J, [F,M] ≤ J, [H,N] ≤ J;
     - t2: KH = H[F,t]Φ(F), the group form of KH/H = Δ²U + 2ΔU;
     - t3: |K| = |K_M|;
     - t4: [Φ(N),N] ≤ K, so the pairing on W is well defined;
     - t5: C_v = F[N,g_v], i.e. C_v/F = η_vY;
     - t6: R(G_v) = [C_v,N]Φ(C_v), tested whenever G_v∖N contains an involution. Per CONTEXT (c3 H6), witnesses have such exterior involutions, and that is what the proof uses.

     **Result: 0 failures.** At order 32: 32 configurations. At order 64: 296 configurations, with 888 (P, N, G_v) triples for t5 and 296 for t6. Orders 128 and 256 were still running when this review was finalised; see the addendum at the end.

     One observation: in every configuration screened, exactly one of the three G_v had an exterior involution. The statement of Lemma 1 omits the involution hypothesis that its proof uses (see Issue 6).
   - **The witness-dependent lemmas cannot be screened directly.** These are Lemmas 2, 3, 5–32u. Their hypotheses (a least witness of order 8192 in a given class) are not realisable at orders 16–256, because no witness exists below order 8192 (r11 Theorem 18). The generator's own scripts test only local module/section models, as the draft admits in §14. This is a structural limit of the screen, not a failure.

**Mechanical outcome: no failure.** The verdict is therefore decided by reading the arguments.

## Issues

1. **(major; scope)** The main claim is conditional. Every result is labelled "least witness … conditional on r11 Thm 18", and r11 Theorem 18 is itself recorded in CONTEXT as conditional. Corollary 33 leaves two families open at order 8192:
   - O2a with |F| = 32, Y = C4×C2⁴ and |J| = 8 (rows 1–6/8, m = 3 configurations, including the "remaining planes" of Lemma 32s);
   - O5-3 with |J| = 4, abelian F ∈ {C4×C2², C2⁴} and Q a fixed elementary plane.

   So the draft does not reach |P| ≥ 16384, and it does not prove the NO statement. This is honest and stated clearly. The verdict cannot be "accept" for the main goal.

2. **(major; Lemmas 16, 17, §6 O1)** The draft reuses r9 Lemmas 7, 8 and 13 "unchanged" at |F| = 64. Those lemmas were proved for the order-4096 section sizes, where the dimensions of Y, W and F/K differ. The draft does not re-check the dimension counts these proofs depend on, such as the contraction-rank and spanning counts. These steps must be re-derived, or at least screened on local section models of the new sizes, before Theorem 22 (exclusion of O1) can be accepted.

3. **(major; Lemma 21)** The draft uses r9 Lemma 15 "without any descent assumption". The original proof used minimal-witness descent. The draft asserts that the descent step is not needed but gives no argument. Theorem 22 inherits this gap.

4. **(major; Lemma 30, Lemma 32d)** The O2b exclusion relies on the r11 Lemma 11/12 module table, and Lemma 32d relies on the r11 Lemma 11 table. Those tables were produced for the order-4096 configuration. The draft does not show, and no script checks, that the rows used are complete for |Y| = 64 with the order-8192 kernel. The local scripts (`local.g`, `o2b*.g`) check the module data at small orders only, so completeness at 8192 is not verified.

5. **(major; Lemma 31 and everything built on it: 32m–32s)** CONTEXT says the printed sentence of r12 Lemma 31 is true only by exhaustive lift enumeration. The draft's Lemma 31 re-proves it by citing r11 Lemmas 8–10 ("lines 147–203"). However:
   - It does not show that the r11 hypotheses (|K| = 2 and the long/short split) hold in the O2a setting.
   - Lemma 32s reuses "the long |K| = 2 argument in Lemma 31" in the quotient by C. It asserts that the argument "uses only the kernel isomorphism, not overgroup isomorphisms or minimality in the quotient". That is plausible, but it is not checked line by line.

   Lemmas 32m–32s (and Theorem 32r) are partial exclusions of O2a, which itself stays open, so this does not change Corollary 33's list. It does mean the claimed shrinkage of O2a to "m = 3" is not yet verified.

6. **(minor; Lemma 1 statement)** The identity R(G_v) = [C_v,N]Φ(C_v) is stated unconditionally. The proof uses "the exterior involution", i.e. an involution in G_v∖N, together with [n,g_v²] trivial modulo [C_v,N]Φ(C_v). Without such an involution the step [[n,g],g] ∈ [C_v,N]Φ(C_v) is not justified, because the term [n,g²] ∈ F need not lie there. For witnesses the hypothesis holds by c3 H6 (involution cosets span K/D), so the lemma is correct as used. The citation should still be added. With that hypothesis the identity is confirmed mechanically (t6, 0 failures).

7. **(minor; Lemma 1, |K| > 1)** "|K| = |K_M| > 1" is justified by "the r4 NO review's exclusion of class-at-most-two kernels with elementary derived subgroup". K = 1 means N' is elementary and central in N, so this citation is correct. It should name the exact r4 statement.

8. **(minor; Theorem 32u)** The counting step is correct:
   - a linear map from a plane is nonzero on 0, 2 or 3 directions;
   - the constant value in (6), summed over the three lines, is a multiple of three, which forces the first count to be 3 and the second to be 0.

   However, "descent follows" when a_v ∈ X_0 on some line (R(G_v) = J everywhere) relies on an unstated least-witness descent: passing to P/J. It should cite the descent lemma, namely c3 H1 Theorem 3 / Theorem 5 tower descent, checking the hypotheses [R,P]R² ≤ γ₃(N).

   The same applies to the step "If J were cyclic … R_v² would also equal this line, a descent". The square subgroups R_v² being equal across v gives a common characteristic rule only after one checks that this is rule-invariant. That check is not written.

9. **(minor; Lemma 32q)** "On the N side every vector outside S has contraction rank at least two … full exterior square there by dimension three and spanning" is asserted without showing that W/S has dimension three in rows 1–6. This holds by the row data, but the row table is in r12, and the draft says it avoids r12 except for the class definitions. State the row dimensions explicitly.

10. **(minor; presentation)** Many proofs refer to "transport", "monotone descent" and "faithfulness of the mixed maps" without precise statements. A reader can reconstruct them from CONTEXT and r10–r12, but a self-contained statement of each would make the verification possible. This is the main reason Issues 2–5 could not be resolved within the time budget.

## Checked and found correct

- **Lemma 1** (general identities t1–t5 and t6 under the exterior-involution hypothesis): proof read, and mechanically screened through order 64 with 0 failures. Orders 128 and 256 were still running at the time of writing.
- **Lemma 2 and Theorem 3** (exclusion of O2c and O3b): the rank-two injectivity step was read and is correct.
- **Lemma 4** (the derived subgroup is never SG(16,13); Z(H) ≤ [H,M], |image in Aut(H)| = 32): aut.g reproduces, and my independent screen through order 256 found 0 failures in 150 groups.
- **Theorem 6** (nonabelian O5-3 excluded, |J| = 2, 4, 8 cases): read and found correct given Lemmas 4–5.
- **Lemma 7** (every order-four subgroup of C8×C2 contains 4Y_M): correct.
- **Lemma 18** (fixed-functional observation, standard Φ_P(C)): correct.
- **Lemma 23** (vanishing of triple differences on W): correct.
- **Lemma 24** (H² is a central line outside J, using H ≅ C4×C2²): correct.
- **Lemma 32t** (projection/linearity identities and formula (6)): correct as read.
- **Theorem 32u, counting core**: correct; the descent citations are missing (Issue 8).

## What remains open at order 8192 (per the draft, accepted as the minimum)

The draft's own list in Corollary 33:

- O2a with |J| = 8;
- O5-3 with |J| = 4, abelian F = C4×C2² or C2⁴, and Q a fixed elementary plane.

The following should also be treated as **not yet verified**, pending Issues 2–5:

- O1 (Theorem 22);
- O2b (Lemma 30, §9–§10);
- the m ≠ 3 reductions of O2a (Lemmas 31, 32m–32s).

The exclusions of O2c, O3b and nonabelian O5-3 (Theorems 3 and 6), and of the O5-3 equal layer (Theorem 32u, modulo Issue 8), are the parts I would accept.

I did not fully check O3a and O4 (Lemmas 8–15 and Theorem 15). Lemma 7 is correct. The remaining steps lift the r10 Theorem 8 method one layer. I found no error in them, but I did not verify them line by line within the time budget. They are therefore listed as unverified, not as refuted.

## Addendum: status of `vlemmas.g` at the time of writing

Orders 16, 32 and 64 are complete with 0 failures (32 + 296 configurations). The order-128 sweep and the 300 s order-256 sweep were still running in the background when this review was finalised. Their output is appended to `verify/vlemmas.out`. Any `FAIL` line there would refute the corresponding Lemma 1 identity, but none had appeared.

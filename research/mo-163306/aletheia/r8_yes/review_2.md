# Review of draft_2.md (round 8, YES track): verifier (opus)

**Verdict: no_proof.** The draft does not claim a witness or a full solution. The mechanical screen found no failure. Every numbered lemma checked out on reading.

## Mechanical screen (STEP 0, done before reading the prose)

1. **Generator scripts rerun.** Outputs are in `vrf2_<name>.out`.
   - chain22, chain42, chain24, chain44, line22, line44, targeted, checksmall, checkrank, verify256, verify256c, replay, info256: byte-identical to the originals.
   - verify128: the same, except for one extra debug line "BASIS 1621 [2,3,4,5]".
   - order256b and scan256b: differ only in timing fields.
   - Not rerun this round, for lack of time: the long scans bases128, scan128a/b, scan256a, high1–3, postall and posttail. Round 1's verifier reran most of them identically, but only partly for high3 and bases128.
2. **Evaluator** (`evaluate.ps1 <file> 900`, run on a local copy in `vrf2_ev\`). Every score matches the draft, and every candidate is `valid:false`.

   | Candidate | Score |
   |---|---|
   | cand_128_1621 | 87.142857 |
   | cand_256_53064 | 87.142857 |
   | cand_256_53089 | 80.714286 |
   | cand_chain_22 (\|P\|=512) | 19 |
   | cand_chain_42 (\|P\|=1024) | 19 |
   | cand_chain_24 | 77.5 |
   | cand_chain_44 | 83.928571 |

3. **Audits.** `audit.py` and `audit2.py` pass, and every histogram matches the draft:
   - order 128: 243 bases, [430,124,80,0,0] and [954,284,336,8,0], 2216 rows;
   - order 256: 250 unique eligible bases, 233 of them covered by the high runs;
   - audit2 ends with "Revision 2 ... agree".
4. **My own lemma test** (`vrf2_lemmas.g` with drivers lemA/lemB/lemC). It enumerates every configuration (D, α, b, t) of the draft's Case-2 shape and tests the lemmas on each:
   - L1: marking and IdGroup of the G_i.
   - L2: the formulas for N'/D' and M'/D', P'≤N' in the nonfaithful case, |W|≥8 with W≅C2³ at equality, Z(M)≤D, and faithfulness of t.
   - L3: every abelian normal F with M/F≅C4.
   - L4: the Burnside/norm step and the elementary case.
   - L5: M^ab≇N^ab for r≤3.
   - L5a: parity.
   - L5b: the Step-1 dimensions, U fixed, and the R/L separation.

   Results:
   - |D|≤16 (|P|≤256): 64 configurations, 42 faithful. **0 failures.**
   - |D|=32 (|P|=512): 819 configurations (459 faithful, 360 nonfaithful). Test counts: l3F 96, l4inv 558, l4el 296, l5 86, l5a 349, l5b 1 (the p=0 branch). **0 failures.** M≅N never occurs (mn=0).
   - |D|=64 (|P|=1024, filtered to rank-5 elementary Y or rank ≤3): **did not finish** within the 560 s cap, so there is no coverage at this order.
5. **Extra check** (`vrf2_chainL.g`). For each chain construction it reports the number of involutions in N∖D and in M∖D, the orders |M'| and |N'|, K0, R(M), R(N), L(M) and L(N). All values match the draft's table and are consistent with Lemma 5b:
   - chain22: 16 and 16 involutions; |M'|=|N'|=4; K0=1; R=[1,2]; L=[1,1].
   - chain42: 0 and 16 involutions; |M'|=|N'|=8; K0=1; R=[1,4]; L=[1,1].
   - chain24: 64 and 32 involutions; |M'|=|N'|=16; K0=1; R=[4,2]; L=[4,1].
   - chain44: 0 and 32 involutions; |M'|=|N'|=32; K0=1; R=[4,4]; L=[4,1].

The mechanical screen found no failure.

## Reading of the lemmas

- **Lemma 1** (construction / marking). Correct.
- **Lemma 2.** Correct:
  - N'/D'=(α−1)Y and M'/D'=(bα²−1)Y+(c−1)Y;
  - the reproof of faithfulness via Theorem B;
  - |W|≥8, with equality only for C2³;
  - Z(M)≤D.
- **Lemma 3.** Correct, in both the DF<M contradiction and the DF=M pairing bound.
- **Lemma 4.** Correct: the norm d̄∈X²T, and the Burnside unipotence step.
- **Lemma 5.** Correct. The mod-4 chain gives the 128/32 vs 64 count.
- **Lemma 5a** (parity). The argument is correct; see issue 2 for a missing hypothesis in the statement.
- **Lemma 5b** (Y≅C2^5 is impossible). Correct. I checked Steps 1–3 in detail:
  - additivity of a_v, using u_v^w∈ker X;
  - j=0 and β(U,U)=0;
  - |L(N)/K0|≤2 and |L(M)/K0|≥4;
  - the p=0 branch, which gives R(N)>R(M).

  My test exercised one p=0 instance at |D|=32 and found no failure.
- **Lemma 6** (transversal; ord α divides |D|). Correct.
- **Lemma 7** (the abelianization/power formula). Correct.
- **Rank-4 paragraph** (unnumbered). Correct, but terse.
- **screen.g.** The involution-count rotation (the bz²D and bcz²D counts are equal via t) is sound.

## Issues

1. **(minor, §4: computational exclusions).** Two points:
   - The F1/F2 exclusion at |D|=128 depends on the CONTEXT facts and on screen.g being correct. The long scans were not all fully rerun by either verifier, and the ROW representatives in high2 are nondeterministic. State these exclusions as computational and conditional.
   - At |D|=256 only ranks ≥6 (with elementary Y) are excluded; ranks 4–5 are only sampled. This must not be cited as closing |D|=256.
2. **(minor, Lemma 5a: statement).** The proof uses an involution in N∖D, through the norm argument, but the statement does not list this hypothesis. It holds in any witness. Add it to the statement.
3. **(minor, §5: chain constructions).** chain42 and chain44 have no involution in N∖D, so they fail the witness necessary conditions. The draft says so. Their scores (19 and 83.9) are therefore not evidence of near-misses within the admissible region.
4. **(minor, rank-4 paragraph and "Open" list).** Unnumbered and terse. Give them lemma numbers with full proofs before anyone cites them.
5. **(cosmetic, verify128).** The output contains an extra debug "BASIS" line that is absent from the archived output. Regenerate or document it.
6. **(minor, scope of tests).** The chain line test in the draft covers only m=k. My chainL check adds chain24 and chain42, both consistent. My lemma test covers |D|≤32 completely, but |D|=64 is not covered.

No issue is major or makes any claim false.

## proved_partial

- Lemma 1, Lemma 2, Lemma 3, Lemma 4, Lemma 5, Lemma 5a (with the involution hypothesis added), Lemma 5b, Lemma 6, Lemma 7.
- The rank-4 reduction (correct, but terse).
- The consequence d(D)≥6 when Y=D/D' is elementary.
- Computational and conditional: F1/F2 exclusion at |D|=128; at |D|=256, exclusion of ranks ≥6 with elementary Y.
- None of the seven candidates is a witness (verified by the evaluator).

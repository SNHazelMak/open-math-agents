# Review of Round 9 NO, draft 2

**Verdict: no_proof.** The draft does not claim the main result, which is that no $P$ exists. All partial claims I checked are correct as stated, conditional on the cited earlier-round results. I found no false claim, and no mechanical failure.

## Mechanical screen

The GAP version is 4.16.1. All CPU times are measured with `Runtime()`.

1. **Generator scripts.** I reran all 12 `.g` files in `r9_no`: boundary, controls, cyclic8, extra, guards, lastlinear, layers, modules, moreplane, plane_revision, ranks and revision. The outputs are in `verify\*.rerun2`.
   - Every run printed its completion message.
   - I diffed each output against the saved `.out`, ignoring CPU lines. The only difference is the line number in the harmless "unbound global `Candidate`" warning from `evolve/evaluate.g`, which has since been edited by another session.
   - Every count quoted in §6 matches the output. Specifically:

| Script | Counts in the output, all matching §6 |
|---|---|
| ranks | 540 IDs; 1,104 markings |
| guards | [42, 2, 10]; the "44 fixed-line cases" in §6 are 42 + 2 |
| modules | 672 triples; 168 plane; 168 regular |
| extra | 672 tensor choices; 140 triples |
| lastlinear | 225 tuples, of which 9 compatible; 68 planes over 51 IDs |
| plane_revision | 373 / 77 / 11 / 2,112; 1,152 / 384; 273 / 12; 4,158 / 714 |
| revision | 66 quotients, of which 18 stable and 4 square-compatible; 238 / 210; 18,039 / 77 / 2,259 / 18 |
| cyclic8 | 43,008 / 14,592 / 1,056 / 3,840 / 640 / 2,432; 1 elementary and 7 mixed projections |
| moreplane | orders 32, 32, 4, 2, 2, 16 |
| boundary | the m = 4 and m = 3 controls, as stated |

2. **Evaluator.** No `.g` file in `r9_no` defines `Candidate()`; I checked with `Select-String`. So `evolve/evaluate.ps1` does not apply, and no witness is proposed.

3. **New independent screen.** I wrote `verify\review2_screen.g`, with output in `verify\review2_screen.out`. It runs under a 420 s CPU cap.
   - **Groups visited.** It visited 4,143 IDs:
     - orders 16, 32, 64 and 128 completely (14, 51, 267 and 2,328 IDs);
     - order 256 with stride 5 (1,483 of 56,092 IDs) until the cap was hit.
   - **Configurations.** It uses Case 2 markings ($MN=P$, $M\neq N$, both maximal with the right quotients), in two tiers:
     - **Tier "w":** only $|\Phi(M)|=|\Phi(N)|$ is required. There are 62,436 configurations.
     - **Tier "i":** $\mathrm{IdGroup}(M)=\mathrm{IdGroup}(N)$ is also required. There are 5,546 configurations.
   - **What it checks.** Each claim is tested exactly under the hypotheses its written proof uses:

| Claim tested | Tier w | Tier i |
|---|---|---|
| Theorem 2: $[L:B]\ge2$ | 62,436 | 5,546 |
| Theorem 2: structure in the equality case | 46,964 | 3,648 |
| Theorem 2: the $\Omega$ step | 5,028 | 112 |
| Lemma 3 (core identities, the subgroup $S$, exterior lifts) on configurations with three exterior involutions | 4,556 | — |
| Proposition 3a: faithfulness and rank claims, under its stated guards | 4,004 | — |
| Lemma 6: identities when $B\cap D=F$ | 3,124 | — |
| Lemma 4: $\dim W\ge4$ | 28 | — |
| Lemma 4, dichotomy at dimension 4: plane case | 8 | — |
| Lemma 4, dichotomy at dimension 4: regular case | 20 | — |

   - **Results.** There are **0 failures**.
   - **Coverage limit.** None of these configurations satisfies all of $G_1\simeq G_2\simeq G_3$. The simultaneous hypotheses of Lemmas 8–15 are therefore checked only by the generator's local models, as the draft itself admits in §6. This screen does extend Review 1's coverage: it reaches the three-exterior-involution branch, which `lemma_screen.g` never reached.

## Independent reading

I checked these steps line by line:

- **Lemma 1, Theorem 2, Lemma 3, Corollary 5.** These were certified in Review 1. I rechecked them.
- **Proposition 3a.** I checked the derivation of $t^4\in XZ\cap AF$ and the index formulas.
- **Lemma 4** and **Lemma 6**, including formula (1).
- **Lemma 7.** This also holds for general $|F|$, with $|J|=|F|/4$.
- **Lemma 8.** I checked the tensor argument $b_v=\ell_v\otimes\kappa_v p_v$.
- **Lemmas 9, 10, 11** and **Theorem 12.**
- **Lemma 13.** I checked:
  - centrality modulo $C$, and $H'\le C$;
  - formula (3);
  - the subcases $m=2$ and $m=3$, with $\Phi(H)\le C$.
- **Lemma 13a.** I checked:
  - the choice of the line $O$, with $F'\le O$ and $[K,N]\le O$;
  - $e^2=1$;
  - formula (2) applied with $O$.
- **Lemma 13b.** I checked:
  - for $r=1$, the Frattini orders 4, 4, 2;
  - for $r=2$, that $p=q_0$, and the counts of nondegenerate forms: 0 or 4 on the $N$ side, but exactly 2 on the $M$ side.
- **Lemma 14.** I checked:
  - the $\Delta$ table, entry by entry;
  - $z_1=z_2=0$;
  - the non-elementary case, via the quotient by $\Phi(K)[K,P]$;
  - $K_MK/K=\langle w+k\rangle$.
- **Lemma 15.** I checked:
  - $[h,t^2]=1$;
  - the identities for $[w,g_i]$, $[k,g_i]$ and $[a_i^2,g_j]$;
  - that $[f_i,g_j]$ is bilinear and alternating;
  - formula (4);
  - that $Z_i=K$ for two indices but is smaller for the third.
- **Theorem 16.** The case coverage is right: Lemma 4's dichotomy, then Lemmas 13–13b for the plane and Lemmas 14–15 for the regular action. The size arithmetic follows from Corollary 5 together with $|F|\ge16$.
- **Proposition 17.** I checked:
  - the choice of $t$ and the two projection types;
  - the proof that $t^4\in HF\Phi(D)$, including the sum over the three lines and the invertibility of 3;
  - the elementary-sum contradiction showing that $D/H$ has an element of order 8;
  - $X<D$ and $|\Delta(D/H)|\le4$;
  - the exclusion of the regular action, and of the first projection type in the plane.

## Issues

1. **(scope: no_proof) Whole draft.** The main question is not settled. At order 4096 the case $|F|=16$, $|N/F|=64$ remains open, with $N/N'$ of type $C_4\times C_2^4$, $C_4^2\times C_2^2$ or $C_8\times C_2^3$ (the last restricted by Proposition 17). All orders above 4096 are also open. The draft states this correctly in §6.
2. **(minor) Coverage of the joint hypotheses, §6 and all of §§3–5.** Neither the generator's tests nor mine contain a single group satisfying the simultaneous hypotheses of Lemmas 8–15 ($M\simeq N$, all $G_v$ isomorphic, and three exterior involutions). Those exclusions rest on the proofs alone. I checked the proofs, but no empirical cross-check exists. The draft acknowledges this.
3. **(minor) Lemma 13b, the $r=2$ step.** The value $[f,u_v]$ is computed modulo $K$ but then read in $J/K_M$. This is valid through the identification $J/C\cong JK/K$ (since $C=J\cap K$), but that identification should be stated explicitly.
4. **(minor) Lemma 15, and the non-elementary case of Lemma 14.** Both use the step "$[F,P]$ central $\Rightarrow [F,P']=1$" without naming it. It is the Three Subgroup Lemma (Hall), and should be cited at that step.
5. **(minor) Theorem 16, the claim $d(N')\ge3$.** This depends on Round 8 NO Corollary 28 *as corrected by its review* (issue 1: class at most two of $N/\Phi(F)$). §6 says so, but the proof of Theorem 16 should cite the corrected version directly.
6. **(cosmetic) Lemma 8.** The identity "$[f,d]=f^{-2}$" is stated in a quotient where both sides are trivial, because $[F,D]\le C$. It is harmless but misleading, and should be removed or restated.
7. **(cosmetic) §6, guards.** "44 relevant fixed-line cases" corresponds to the printed vector [42, 2, 10] as 42 + 2. The script's label should say so.

## proved_partial

The following are fully correct, conditional on the cited inputs: R1 Lemma A and Theorem 4, R2 Lemma 10, R4 kernel-class theorem, R5 Theorem 8, R6 $|F|\ge16$, R8 Theorem 21, and R8 Corollary 28 with its review fix.

- Lemma 1, Theorem 2, Lemma 3, Proposition 3a, Lemma 4, Corollary 5
- Lemma 6, Lemma 7, Lemma 8, Lemma 9, Lemma 10, Lemma 11
- Theorem 12 ($|P|\ge4096$)
- Lemmas 13, 13a, 13b, 14, 15
- Theorem 16
- Proposition 17

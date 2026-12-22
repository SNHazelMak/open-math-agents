# Review 1 of `r9_no/draft_1.md` (Round 9, NO track)

**Verdict: no_proof.** The draft claims only partial results: Theorem 12 ($|P|\ge4096$) and Theorem 16 (an exclusion at order 4096). It says explicitly that it has no disproof at arbitrary order. No mechanical failure was found. On reading, the chain Lemma 1 – Theorem 12 is correct. Lemmas 14–15 / Theorem 16 were only skimmed and are not certified.

## Mechanical screen

1. **Generator scripts rerun.** All nine scripts in `r9_no` were rerun with GAP 4.16.1 (`boundary`, `controls`, `extra`, `guards`, `lastlinear`, `layers`, `modules`, `moreplane`, `ranks`). Outputs are in `verify\*.rerun`.
   - Each run prints its completion message.
   - Each output matches the saved `.out` except for CPU-ms lines. `ranks` also differs in the interleaving of stderr lines.
   - The counts quoted in §6 agree with `ranks.out`: 540 IDs, 1,104 markings (8+80+640+296+80), 308 maximal-rank cases, 100 strict-third-layer cases, and 16 equal-involution cases.
   - The columns `equalExterior` and `uniform` are 0 throughout. The draft states this correctly: "no equal-kernel-rank case passing the full exterior guards".
2. **Evaluator.** No `.g` file in `r9_no` defines `Candidate()`, so `evolve/evaluate.ps1` has nothing to score. This is consistent with the draft's statement that no witness is proposed. Some scripts read `evolve/evaluate.g`, which prints the harmless "Unbound global Candidate" warning.
3. **Independent lemma screen** (`verify\lemma_screen.g`, wrapper `verify\full.g`, output `verify\lemma_screen.out`; CPU cap 480 s via `Runtime()`).
   - **Enumeration.** All SmallGroups $P$ of orders 16–256 with $d(P)\ge3$ that are non-abelian. For each $P$:
     - every kernel $M$ of $P/P'P^4\to C_4$;
     - every $N\ge\Phi(P)$ of index 4 with $N\not\le M\Phi(P)$;
     - only pairs with $\mathrm{IdGroup}(M)=\mathrm{IdGroup}(N)$ are kept.
   - **Coverage.** IDs visited: 14/14 (16), 51/51 (32), 267/267 (64), 2328/2328 (128), 7452/56092 (256, cap reached). That is 10,112 IDs and 11,178 qualifying configurations.
   - **Checks.** Each check below was run on every configuration that met its hypothesis. Counts are cumulative.

     | Check | What it tests | Count |
     |---|---|---|
     | `T2.LBge2` | the $[L:B]\ge2$ step of Theorem 2 | 11,178 |
     | `T2.eqcase`, `T2.struct`, `T2.LP` | in the case $[L:B]=2$: $A=L\cap D$, $L=A\langle t^2\rangle$, $X\le A$, $[L,P]\le U(M)$ | 5,804 |
     | `T2.descentU`, `T2.descentOmega` | the two descent alternatives | 5,656 and 148 |
     | `L3.Iv`, `L3.oneline` | $I_v=\Phi(G_v)$ and the rank bound of Lemma 3, per line | 10,922 |
     | `L6.(1)` | formula (1): $G_v'=F\langle[n,g]\rangle$, $R(G_v)=K[C,N]\langle c^2\rangle$, $K\le R(G_v)\le F$, $c$ inverted by $g$ | 10,922 |

   - **Result: 0 failures.**
   - **Coverage caveat.** The branch with an exterior involution on all three lines never fired at orders ≤ 256 (count 0). That branch tests the hyperplane $E$, $\sum I_v=L$, $S=HB=AB=[D,M]B\ne B$, the Proposition 3a identities, and Lemma 4. So, as in the generator's own sweep, Lemmas 3a–11 have no SmallGroups test in their full hypothesis. They rest on the proofs and on the constructed controls.

No mechanical failure was found, so the verdict is decided by reading.

## Issues

1. **(scope; not an error) Main claim not attempted.** §6, "Remaining gap". The draft proves $|P|\ge4096$ (Theorem 12) plus a partial exclusion at 4096. It does not claim that $G_1,G_2,G_3$ can never all be isomorphic. Hence the verdict is no_proof.
2. **(minor) Test coverage of the core branch.**
   - Where: §6, first bullet, and Lemmas 3–11.
   - Neither `ranks.g` nor my screen at orders 16–256 reaches the hypothesis "exterior involutions on all three lines with equal kernel ranks".
   - The equality-case lemmas (Proposition 3a, Lemma 4, Lemmas 6–11) are therefore tested only on constructed controls that do not impose $G_1\cong G_2\cong G_3$ or $M\cong N$. The draft admits this ("The tests localize individual claims").
   - The proofs read correctly (see below), but the empirical support is weaker than the bullet list suggests.
3. **(minor) Lemma 15, first paragraph.** "a 2-group acting on the elementary abelian group of order four fixes a line in its dual" implicitly assumes $|K|=4$ in the case $m=3$. Lemma 14 gives only $K_M=K$. The conclusion $B_0=[K,P]<K$ holds anyway for any nontrivial normal $K$ of a $p$-group, so the remark is just a needlessly specific justification. Please state the general fact.
4. **(minor) Lemma 15, final step.** The contradiction "equality of orders of the $Z_i$" requires $Z_i=[R(G_i),G_i]$ to be an isomorphism invariant of $G_i$. It is, provided $R(\cdot)$ is defined functorially, as in §2. Cite that definition at this step.
5. **(minor, unverified) Lemmas 14–15 / Theorem 16.**
   - Within the time budget I could not check these arguments line by line. The places I could not confirm:
     - in Lemma 14, the $\delta_x,\delta_y$ substitutions and the claim that $J/K$ contains a nonzero $f_i$ modulo $U_0$;
     - in Lemma 15, the bilinearity of $[f_i,g_j]$ in the direction variables and the identification $[a_j,g_i]\in hJ$.
   - Theorem 16 is not needed for Theorem 12. I do not list it as proved.
   - `boundary.g`, `lastlinear.g` and `moreplane.g` reproduce their stated local checks, but those are linear-algebra and control-group tests, not tests of the theorem.
6. **(cosmetic) Theorem 2.** "Here $\Phi$ means … generated by squares" is correct only because $P$ is a 2-group, where $\Phi(X)=X^2$. State this.
7. **(cosmetic) §6 references.** Prior-round results are cited by `draft_2.md`/`review_2.md` numbering. Corollary 5 also depends on the Round 8 review's issue-1 correction. That dependence is stated in §6, but it should also appear at the step in Corollary 5 where it is used.

## Independent reading (correct)

- **Lemma 1.** The descent works with different functors on kernels and overgroups.
- **Theorem 2.**
  - $AB=L$ gives $L\cap D=A$ and $L=A\langle t^2\rangle$.
  - The $U(M)$ descent is valid.
  - In the $\Omega_1$ alternative, $t^4\notin W$ forces the involutions of $L$ into $A$.
- **Lemma 3.** $S=HB/B$ follows by the commuting basis-lift argument, and $S\ne0$ because $t^2\in B\setminus A$.
- **Proposition 3a.**
  - $u_v^2\equiv t^4 \bmod FZ$.
  - Without involutions, $t^{12}\in XZ$, so $t^4\in XZ$.
  - The index formulas and the descent removing the exterior hypothesis are valid.
- **Lemma 4.** Rank 1 gives a common functional. For rank 2, $pq=0$ gives the plane case and $pq\ne0$ the regular case.
- **Corollary 5.** Valid with the Round 8 Corollary 28 input, as corrected in that round's review.
- **Lemma 6 / formula (1).** Proof checked; the formula is also confirmed by the screen.
- **Lemma 7.** $T=JK$ via Dedekind.
- **Lemma 8.** The tensor $b_v=\ell_v\otimes\kappa_v p_v$ argument is valid, as are the $|K|=2$ and $|K|=4$ cases.
- **Lemma 9.** The pencil radical and the common isotropic hyperplane are valid, including $[f,u_v]\equiv[[d,u_v],t]\bmod K$.
- **Lemma 10.** The $(v-1)\omega$-in-plane argument is valid.
- **Lemma 11.** The $Z_v$ descent is valid.
- **Theorem 12.** Follows from the above.
- **Lemma 13.** Checked, including the $m=3$ alternating diagonal and $C\le K_M$.

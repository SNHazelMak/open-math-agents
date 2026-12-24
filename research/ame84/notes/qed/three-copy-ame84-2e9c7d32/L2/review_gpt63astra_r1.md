# Review of `L2/proof_gpt63astra_r1.md` (independent verifier, r1)

**Lemma under review (L2).** The unrestricted AME(8,4) three-copy relaxation with
replica symmetry, degree-six lifts of flatness, and ordinary and third-replica-transposed
positivity reduces to 57 averaged permutation moments, of which 54 are fixed.

**Verdict: ACCEPT.** The lemma is correct as stated. The proof establishes exactly this,
and the relaxation is stated explicitly in §1. The supporting claims in §4 and §5 are
stronger than the lemma. I found no error in them. One caveat applies: for those two
sections my independent confirmation is numerical, described below.

## What was re-run

| Script | Result |
|---|---|
| `check_dimension_gpt63astra_r1.py` (prover) | Re-run with Python 3.12 (~4 s). The output matches `check_dimension_gpt63astra_r1.out` line for line. 57 orbits and 3 free entries. Ordinary blocks: 51, order 54, rank 54. Transposed blocks: 83, order 149, rank 82. All principal minors are ≥ 0 at the four points. |
| `review_check_gpt63astra_r1.py` (mine, output `.out`) | Independent of the prover's orbit formula and matrix forms; see (A)–(D). ~5.5 min. `ALL CHECKS PASSED`. |
| `review_check2_gpt63astra_r1.py` (mine, output `.out`) | Checks that the moments are real and recomputes the weight distribution. |

## Step-by-step check

1. **The relaxation and its lift (§1). Proved; checked by hand.** Equation (1) is the
   linearization of $\rho_A\otimes\rho\otimes\rho=(\operatorname{Tr}\rho)\,d^{-|A|}I_A\otimes\rho\otimes\rho$
   with $|A|\le4$. The proof states purity as left and right replica invariance,
   $U_\pi\Omega=\Omega=\Omega U_\pi$. This is valid for $\rho^{\otimes3}$ with $\rho$ pure,
   and it is the relabelling Pandya uses (Lemma 1). The relaxation assumes nothing else.
   - The constraint set is convex.
   - It is invariant under site permutations, under $\Omega\mapsto U^{\otimes3}\Omega U^{\dagger\otimes3}$ for local unitaries $U$ (the transposed cone transforms by $U\otimes U\otimes\bar U$), and under entrywise conjugation.

   Averaging therefore preserves feasibility. No hidden hypothesis is introduced.

2. **Commutant (§2). Proved.** The transitivity sketch for the local Clifford group is
   terse. It is not needed, because the constraints are invariant under all local unitaries.
   Haar twirling and Schur–Weyl duality (with $d=4\ge3$) give the six independent
   permutation operators directly. The two-qubit Clifford group is also a unitary 3-design.
   The weight-distribution formula was recomputed and gives
   $(1,0,0,0,0,840,4620,21000,39075)$, which sums to $4^8$ (check2).

3. **Orbit count (§3). Computer-assisted exact.** Check (A) generated the group by brute
   force. Constant left and right multiplication together with inversion act on the six
   letters as a group of order 72, the wreath product. Its orbits on the 1287 $S_8$-histograms
   number exactly **57**. Each orbit receives a unique label $(x,y,z;u,v,w)$ from the
   prover's canonical form. I also checked the hand count $10+8+14+15+10=57$.

   Without the real average, the order-36 group has 60 orbits. Exactly 3 pairs are
   exchanged by inversion, and all six of those orbits are deletable (check2). Their values
   are therefore fixed and real. This confirms the §3 remark that all moments are real even
   before real averaging.

4. **54 fixed entries and formula (2). Computer-assisted exact.** Check (B) builds the
   deletion equations myself. Testing (1) against the commutant basis gives
   $L(g)=d^{-k}L(\tilde g)$, where:
   - replica $r$ has $k\le4$ movers in $g$;
   - $\tilde g$ is $g$ with $r$ removed by partial trace of each local permutation;
   - normalization is $L(e^8)=1$.

   Gaussian elimination over $\mathbb Q$ on the 57 orbit variables gives a consistent
   system of rank **54**. All 54 determined entries agree with
   $F=4^{\max(2z-E,\,2w-O)}$, with 0 mismatches. The 3 undetermined orbits are exactly
   $(0,0,0;2,3,3)$, $(0,1,1;2,2,2)$ and $(1,1,1;1,2,2)$, as claimed. I also checked by hand
   the derivation of $F$ from $d^{-k-\min(h,8-h)}$ and the argument that every free orbit
   has $z+w=3$.

5. **Equivalence with the Appendix A matrices (§4). Not needed for the lemma; supported
   numerically.** Check (C) builds the positivity blocks independently:
   - the coefficients $c=(G^{-1})^{\otimes8}L$ are expanded in the permutation basis;
   - ordinary positivity uses the irreps of $S_3$ (trivial, sign, and the orthogonal standard representation), all present in $(\mathbb C^4)^{\otimes3}$ with multiplicities 20, 4, 20;
   - transposed positivity uses explicit $64\times64$ partial transposes, decomposed into two characters and one $2\times2$ block on $\operatorname{span}\{V|0\rangle,W|0\rangle\}$. I checked numerically that this is a faithful \*-representation of the 6-dimensional algebra.
   - Controls: the twirled $|0\rangle^{\otimes8\otimes3}$ and the maximally mixed state pass.

   At Pandya's `c8_4.trial` point the minimum relative eigenvalue is $-2.6\times10^{-14}$
   (ordinary) and $-1.4\times10^{-16}$ (transposed). These are numerical zeros. This is
   independent float confirmation that the point is feasible.

   Check (D) samples 48 random integer points around the trial point at radii 0.01–2. It
   compares the prover's exact minor tests, run unmodified apart from capturing the
   assertion, with my eigenvalue test. Both components agree at all 48 points:
   - 8 points pass both tests;
   - 7 pass only the transposed test;
   - 33 fail both.

   The line "ambiguous 15" in the output only means that a minimum eigenvalue lies within
   $10^{-7}$ of 0. That is expected at feasible points, because replica support forces a
   kernel. Every verdict in the tally agrees.

6. **Affine dimension three (§5). Computer-assisted exact (prover), numerically
   corroborated.** The four points $N/q$ and $(N+e_i)/q$ are affinely independent, and the
   prover's integer principal-minor check passes at all four. That check is correct for
   real symmetric matrices, and the phase bookkeeping using $\omega+\omega^2=-1$ is
   asserted. Its exactness relies on §4, for which I have the numerical agreement from (D).
   The perturbations of $10^{-20}$ cannot be resolved in float. §5 is a strengthening
   beyond the lemma.

## Minor remarks (no effect on the verdict)

- The §2 Clifford transitivity argument would be cleaner if replaced by the local-unitary twirl or Witt's theorem for $Sp(4,2)$. As written it is sketchy but not wrong.
- The "57" depends on including inversion, that is, the real average. The lemma says "averaged", and §1 and §3 say so explicitly, so this is consistent.
- The lemma does not claim, and the proof does not show, that any of the 3-parameter tables is realizable by a state. The proof says so correctly.

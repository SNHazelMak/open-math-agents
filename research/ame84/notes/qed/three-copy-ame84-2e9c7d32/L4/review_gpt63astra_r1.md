# Review of `proof_gpt63astra_r1.md` (L4, round 1)

**Verdict: gap.** No separator is claimed, and none is found. The document correctly says that C3 and AME(8,4) remain open. Its computations reproduce exactly, and its stated checks are sound. However, the "common rational point" violates a valid S2 identity, as the document itself shows. It is therefore not a checked feasible point for the L4 dictionary, which according to `../plan.md` §L4 must include the S1/S2 relations. The relaxation that the point does satisfy is described informally: two Gram blocks, S1, and only the one-vertex S2 rows at aligned terminals. That relaxation is not specified precisely enough to support a clean Farkas statement saying that no separator exists within a stated scope. L4 is still unresolved: there is no separator and no feasible point.

## Replay (computer-assisted exact)

I ran both cited scripts with the requested interpreter (`-B`, assertions enabled). Both exited with code 0, in about 2.5 minutes and 0.4 minutes respectively. The new outputs (`scratch/rerun_sector.txt`, `scratch/rerun_controls.txt`) match the saved `sector_gpt63astra_r1.out` and `controls_gpt63astra_r1.out` byte for byte. The rerun also executes `twisted-44-nogo-96644ba6/survey_checks.py`, which verifies the one-copy oracle $M=P_W/4$: it has character $T=-i$ and flat four-site marginals. Every number quoted in the proof matches the output:

- the anchor overlaps $4^{-7}$ (60 orbits) and $4^{-6}$ (4 orbits);
- the nonzero entries with both relative turns nonzero: 22,681 ordinary and 40,097 mixed;
- the minimum slacks;
- the 700 direct-contraction controls per family, including 149 imaginary values and 41 $D$-loops in the mixed family;
- the one-ket S2 passes: 4,064 ordinary and 3,232 mixed;
- the two-ket S2 failures: 65 of 254 ordinary and 60 of 202 mixed;
- the residual $376712317267753/(1.6\cdot10^{20})$.

I separately checked that all 256 seeds, including the supplemental orbit $(0,1,4),(0,2,3)$, are distinct. The script itself asserts distinctness only for the first 252 seeds. I also checked the count of 20 cyclic four-set orbits by Burnside: $(70+2+6+2)/4=20$.

## Step checks

1. **Tests are necessary (proved).** The Gram matrix of any finite family of vectors $(I\otimes T^r\otimes T^t)W(A,B)z$ is positive semidefinite. In the mixed family, $\langle z_m,Xz_m\rangle=\operatorname{Tr}(\rho^{\otimes3}X^{\Gamma_3})$ because $\bar\rho=\rho^T$. The characters are $(-i,-i,+i)$, as the L4 statement requires. The proof's reduction to simultaneous motion is justified: $D\otimes D$ commutes with the swap, and $(D\otimes D)|\omega\rangle=|\omega\rangle$ because $D$ is real diagonal $\pm1$. Hence $T^{\otimes3}W(A,B)T^{-\otimes3}=W(\pi A,\pi B)$. No unjustified site permutation, Clifford twirl or conjugation is used.
2. **Dictionary convention (computer-assisted exact).** `controls` compares `diagram` and the path contraction against a direct sparse tensor computation on an actual $T=-i$ eigenvector, including nontrivial turns such as $(2,7)$ and $(5,3)$. This check is independent of the formal values.
3. **Sewing (proved).** The four-wire, same-gain contraction is flatness of the $T^g$-rotated cut, which is S1. I checked the two-gain case: each orbit has length $l$ and $lh/4$ wraps. For $h=1,\dots,7$, $lh/4$ is always odd, so each loop carries a $D$ and has trace 0. The shared-vertex and disjoint-pair commutation arguments are correct. The code also asserts that every eligible first choice gives the same value, and that the result agrees with $\chi$ on sewable one-pair diagrams.
4. **Terminal values and S2.** The gauge independence of the one-exception rule follows from $TM=MT=\mu M$. The one-vertex S2 vanishing is correct: the operator $\sum_p\operatorname{sgn}(p)P_p E_\pm^{\otimes3}$ is zero because $\operatorname{rank}E_\pm=2$. The rewiring preserves the destination multiset, so every term remains a one-exception terminal. In `rank_two`, the parity of $S_3$ and the factor $1/8$ are correct. Dropping the original wire twists is harmless, because the inserted operator is zero.
5. **Positive definiteness (computer-assisted exact).** The Schur complement reduces the claim to $G-hh^\dagger\succ0$. $R$ correctly bounds the orbit sums of $|N(G-hh^\dagger-I)|$. Both diagonal terms are included: $|h_a|^2$ via the ceiling term at $j=a$. Both group actions (relative turns and joint seed motion) preserve $|G_{ij}|$ and $|h_j|$, and they map column orbits to themselves. So the representative rows suffice. A weighted row sum strictly below 1 bounds the spectral radius of the Hermitian matrix $X$ below 1. Both families pass with large positive integer slack.

## Gap

- The assignment fails a valid cross-vertex S2 equality. The exhibited row is the source ports $(0,1,10)$ with $E_-$ on seeds $(0,208)$, and it has a nonzero exact residual. So the point is infeasible for any dictionary containing S2, which L4 prescribes. Consequently the reported Gram positivity does not exclude separators built from S1, the full S2, and these Gram blocks. The proof states this limitation honestly ("not a Farkas certificate", "cannot be interpreted as an operator").
- The relaxation the point does satisfy is not given as an explicit finite list of equality rows. It consists of S1 on encountered diagrams, one-vertex S2 only at fully aligned free terminals, and arbitrary zeros on 'unassigned' terminals. The uncoloured L2–L3 blocks are tested separately rather than jointly with the decorated vectors.
- Missing for L4: a joint free-coordinate search, or an exact Farkas LP/SDP, with the cross-vertex rank-two rows included; joint Gram blocks combining the uncoloured and decorated vectors; and the hard sector moment SDP. These items are listed in the proof's §4.

No error was found in any claim the proof actually makes. There is no hidden hypothesis, because no conclusion about C3 or AME(8,4) is drawn. Neither C3 nor the disproof of AME(8,4) is established.

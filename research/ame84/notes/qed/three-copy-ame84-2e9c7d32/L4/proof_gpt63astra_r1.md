# L4, round 1 — character-sensitive three-copy Gram tests

**Open. No separator and no counterexample to C3.** I obtain a common rational point for a **restricted, formal diagram relaxation**, not for the full supported moment SDP. It passes both uncoloured families of L2–L3, two extra Gram matrices of order **16,385 each**, rotation and flat-cut sewing on the wire diagrams below, and a class of rank-two identities. An explicit additional rank-two identity **fails** at this point. Thus the point cannot be interpreted as an operator on the physical tensor space. This failure is not a contradiction for other choices of free moments.

Results below are **proved** except for items labelled **computer-assisted exact**. No numerical eigenvalue test is used for the reported bounds.

## 1. Necessary tests

Use the literal site order $(0,4,2,6,1,3,7,5)$, so within each half $T$ shifts by one, applying $D=\operatorname{diag}(1,1,-1,-1)$ at the wrap to position zero. Put $\mu=-i$. The two input vectors are

$$
z_o=\psi^{\otimes 3},\qquad z_m=\psi\otimes\psi\otimes\bar\psi.
$$

Their characters under the three separate turns are $(\mu,\mu,\mu)$ and $(\mu,\mu,\bar\mu)$, respectively, since $T$ is real. With $F_{ab}(C)$ swapping replicas $a,b$ on $C$, put $E_{23}(C)=F_{23}(C)^{\Gamma_3}$, the product of the **unnormalized** $|\omega\rangle\langle\omega|$, $|\omega\rangle=\sum_{a=0}^3|aa\rangle$. Define

$$
W_o(A,B)=F_{12}(A)F_{23}(B),\qquad
W_m(A,B)=F_{12}(A)E_{23}(B).
$$

For each family use the Gram of $z$ and

$$
(I\otimes T^r\otimes T^t)W(A,B)z,\qquad
 0\le r,t<8,\quad (A,B)\in\mathcal P .
$$

Here $\mathcal P$ has 256 ordered seeds specified below. This is positivity of every square of a linear combination of the indicated maps. In particular, the twists occur **between** $W_i^\dagger$ and $W_j$ in the tested products. In the mixed case the row on the ordinary functional is

$$
\ell\left(\left[W_i^\dagger (I\otimes T^{r_j-r_i}\otimes T^{t_j-t_i}) W_j\right]^{\Gamma_3}\right),
\qquad
\ell(Q)=\operatorname{Tr}(\rho^{\otimes 3}Q).
$$

This follows by transposing replica three in the trace pairing, not by transposing individual factors and preserving their order. In path evaluation, the third leg is directed backwards in the mixed case and carries $T^{-t}$ for a relative turn $t$. Cups and caps then connect ket to bra, possibly via other bends. All scalar variables in both families are the **same** oriented closed diagrams. These are necessary tests by the positive-operator argument of P. Pandya, [arXiv:2612.37243v1](https://arxiv.org/abs/2612.37243v1), §3.2 and Appendix A; the decorated dictionary here is additional.

The only site reduction used for these decorated matrices is simultaneous cyclic motion. In fact $T^{\otimes3}W(A,B)(T^{\otimes3})^{-1}=W(\pi A,\pi B)$: the repeated gate commutes with each swap and preserves each cup because $D$ is real orthogonal. Thus simultaneous motion multiplies all vectors by a common phase and rotates the seeds. This also shows that allowing *all three* independent output turns adds only duplicates up to phases: subtract the first turn from all three and rotate the seed. The same argument does not license arbitrary site permutations, local Clifford twirling of the decorated entries, or conjugating the sector. No such averaging is used.

**Seed specification.** All indices in the script are positions in the indicated order, starting at zero. For each lexicographically least four-set $A$ under cyclic motion (20 representatives) and $k=0,1,2$, take a three-set $B$ with $|A\cap B|=k$ minimizing the bytewise SHA-256 digest of the concatenated increasing lists $A,B$ (one byte per position), with lexicographic tie breaking. This merely makes a reproducible sample. Add the three literal cuts $0246,0127,0235$, converted to positions, each with $B=(0,5)$ in positions. Finally add $A=(0,1,4),B=(0,2,3)$ in positions, chosen to encounter the third free ordinary invariant. Take all four joint turns of each seed. The script verifies the distinctness of the first 252 seeds and coverage of all 70 oriented four-sets; the last orbit has $|A|=3$ and period four. Hence the count is $1+256\cdot64=16385$ per matrix.

## 2. Common rational assignment

Use the [C3 structural plan](../../c3-structural-8e60bbc6/plan.md), S1–S2. Work with at most three ket and three bra vertices, with each wire joining positions in the same cycle half and carrying $D^q$ for $q=0,1$. This class is closed under S1. A wire from position $s$ to $t$ (both taken modulo four within their half) has **gain**

$$
g=t-s+4q\pmod 8.
$$

Turning the ket vertex by $p$ and bra vertex by $p'$ in the S1 substitution changes the gain to $g+p-p'$. This follows from the wrap sign, including for negative turns. If $p_v$ is a system of substitutions, the *original* value is the new value multiplied by $\mu^{\sum_{\rm bra}p_v-\sum_{\rm ket}p_v}$. In particular each ket and bra can be rotated separately; this implements the left and right character equations on these diagrams, not just invariance under conjugation. Summing the eight equations with the projector coefficients gives the corresponding support equation. In the mixed representation the third ket and bra roles are interchanged.

**Sew first.** If a ket–bra pair has at least four wires of the same gain $g$, turn the bra by $g$, paying $\mu^g$ to recover the original value. Splice the two vertices port by port. The coefficient is $4^{-8}$ times the product of all detached loop traces (4 or 0), counting the matched wires as loops as well. Indeed, contracting just four matched wires gives $4^{-4}$ by flatness and the four extra loops in this convention contribute $4^4$. Iterate until no such pair remains. Use value 1 for the empty diagram.

**Why sewing is consistent.** The following is an argument for these particular formal rules, not a claim that all dimension-four operator relations follow from them.

* Rotations act by a change of port coordinates. Given an eligible pair, the aligning substitutions on its two vertices differ from any other alignment of the same gain only by a common turn. That turn cancels along the splices and in the character factor. Other vertices retain their substitutions. Thus sewing is equivariant. One can equivalently specify just four matched wires and weight by $4^{-4}$, tracing the other splices.
* Disjoint pairs commute: align both, delete both specified sets of four wires and compose the same remaining paths; any closed paths give the same traces. The second specified set remains present after the first operation.
* At a shared ket with different bras the two matches each use exactly four positions. Align both bras. Deleting either pair leaves the **same** eight wires on the surviving bra: the external wires previously ending at the two bras occupy complementary positions. The factors are both $4^{-4}$. The argument for a shared bra is the reverse.
* If the same pair admits two different gains, each occupies four positions. Align one. The other four positions are permuted on their own set by a common nonzero displacement $h$ modulo eight, with the wrap signs of $T^h$. Each orbit of that permutation has length $l=4/\gcd(4,h)$; $lh/4$ is odd. Thus it closes with sign gate $D$ and trace zero. Either alignment gives zero.

Since each deletion decreases the vertex count, induction gives agreement for every possible first choice, provided the terminal values respect rotations. The code also checks all eligible first choices for the diagrams evaluated. Reversing all arrows and interchanging ket and bra conjugates the value: the inverse wire has opposite gain, traces are real, and the terminal rules below respect adjoint.

**One-pair terminal values (computer-assisted exact input).** Use $\chi(U)=\operatorname{Tr}(M U)$ for the signed wire permutation $U$ and the rank-four mixture $M=P_W/4$ from the [twisted plan, survey](../../twisted-44-nogo-96644ba6/plan.md) and [exact checker](../../twisted-44-nogo-96644ba6/survey_checks.py). This is not a proposed AME state. The script reruns the checker and reconstructs the four disjoint equal-modulus columns (4,096 terms each). The checker verifies the literal character, and all low-weight Pauli means by anticommutation or exact signed counts for the 266 remaining nonidentity labels. Thus $M$ has both required one-copy support and flatness. For a wire permutation the script sums $i^{p(x)-p(Ux)}$ times the wire sign over words whose image lies in the same column, divided by 16,384; here $Ux$ in the exponent denotes the unsigned word image. This implements $\chi$ using integer counts. On encountered sewable one-pair diagrams it also checks direct agreement with sewing.

**Uncoloured and one-vertex terminal values.** A fully aligned diagram has only same-position identity wires. Its value is given by L2–L3 in the [parent plan](../plan.md), using the rational numbers in Pandya's ancillary `scan/c8_4.trial` divided by the scale and $4^8$. Assigning a common value to uncoloured words of a given canonical histogram is a *choice of coordinates*, not a symmetry assertion about the unknown sector vector. All sewable uncoloured values agree by Pandya's Lemma 1. A fully aligned terminal with at least one pair must have three pairs: with two or fewer, some ket sends at least four wires to a single bra. With three pairs the multiplicities of outgoing wires are $3,3,2$ in some order at each vertex. Hence all nine ket–bra incidences are present. The uncoloured terminal value $f$ is one of the three free numbers of L3.

Here is a slight extension that preserves a class of S2 equations. In a three-pair terminal whose every pair multiplicity is at most three, try to align the wires **except at a single vertex** $v$. Solve $p_b-p_a=g_{ab}$ on the incidences not touching $v$, requiring equal gains on parallel wires there. Leave $v$ unturned. The remaining graph is complete bipartite and connected, so solutions, if any, differ only by a constant. If $v$ is a ket, the aligned wires at the other two kets leave exactly one missing bra port per site. The eight wires from $v$ to these holes define a signed permutation $U$ from the eight ket positions to the holes indexed by site. Replace it by the identity to obtain a fully aligned base. For a bra exception use the signed permutation from the missing ket ports to the exceptional bra ports, again in ket-to-bra direction. Use value

$$
\mu^{\sum_{\rm bra}p_b-\sum_{\rm ket}p_a}\ f\,\chi(U).
$$

For a full alignment use the same prescription with $U=I$. **Every other terminal with two or three pairs is assigned zero.** These rules specify the free coordinates even for unsampled words in this wire class.

To check independence, a common increment $k$ on the aligned vertices gives $T^{-k}U$ for a ket exception or $UT^k$ for a bra exception. The resulting factors $\mu^{-k}$ or $\mu^k$ in $\chi$ cancel the change of the displayed phase. A turn at the exceptional vertex itself acts by right or left multiplication on $U$, giving the required character by $TM=MT=\mu M$. If two exceptions are possible, the graph excluding both vertices is still connected. Match the gauges on this intersection by a common turn, and use the gauge supplied by the other alignment at each exceptional vertex. For same-side exceptions all wires are now aligned. For opposite-side exceptions only wires between those two vertices can be unaligned. Their source and target position sets are identical because all other wires align. Both recipes complete those wires by the same identities and use the same oriented $U$. This proves consistency; the implementation checks agreement when multiple exceptions are detected. A full alignment is unique up to common motion, which preserves its histogram. Adjoint gives $\chi(U^\dagger)=\overline{\chi(U)}$. This proves the needed terminal equivariance and adjoint property.

**One-vertex S2 rows (proved).** At a fully aligned three-pair terminal mark any three outgoing wires of one ket, with destinations in one cycle half. All 48 terms from S2 preserve pair multiplicities, so remain terminal. The other vertices stay aligned off this ket. The identity completion is fixed, hence the sum is $f$ times $\chi$ applied to the alternating rewiring with $E_\pm=(I\pm D)/2$ on the three marked ports. This vanishes because $\bigwedge^3\operatorname{im}E_\pm=0$. The same holds in reverse at a single bra and after gauge substitutions (with the corresponding transformed row). This does **not** prove arbitrary S2 relations.

## 3. Exact positivity check

**Computer-assisted exact.** [Script](sector_gpt63astra_r1.py) and [output](sector_gpt63astra_r1.out). The code uses path composition (`diagram`), the common evaluation above (`evaluate`, `splice`, `align`, `defect`), and integer pairs for real and imaginary parts in units

$$
N=10^{20}4^8=6553600000000000000000000.
$$

All loop multipliers are included. The underlying uncoloured Appendix A positivity tests use L2–L3 as permitted; they are separate blocks, **not** a joint Gram with every decorated vector. The decorated entries are not evaluated by sorting away the twists. In particular the ordinary Gram encounters all three free numbers, the mixed one two. There are 22,681 ordinary and 40,097 mixed nonzero entries with *both* relative turns nonzero among the representative rows, excluding the anchor.

Write the matrix with anchor $z$ first as $\left(\begin{smallmatrix}1&h^\dagger\\h&G\end{smallmatrix}\right)$. The anchor overlap $\langle z,W_i z\rangle$ is real and equals $4^{-7}$ on 60 seed orbits and $4^{-6}$ on four. The script checks that the relative turn $(r,t)$ multiplies this overlap by $\mu^{r+t}$ or $\mu^{r-t}$ as appropriate. All other diagonals are 1. Relative turns and joint seed motion reduce the 16,384 non-anchor rows to 64 representatives, each with 16,384 columns; both actions preserve the absolute entries of $G$ and $hh^\dagger$.

For representative $a$, form a nonnegative integer comparison matrix $R$ by summing over the columns $j$ of each orbit $b$:

$$
R_{ab}=\sum_{j\in b}\left[
{\bf1}_{j\ne a}\left(|\Re(NG_{aj})|+|\Im(NG_{aj})|\right)
+\left\lceil N|h_a||h_j|\right\rceil\right].
$$

Thus $R$ bounds the orbit sums of the absolute entries of $N(G-hh^\dagger-I)$, including the diagonal correction. The code checks $R$ is symmetric and supplies positive integer weights $w_b$ repeated on each orbit. The exact minimum of $Nw_a-(Rw)_a$ is

| family | minimum integer slack |
| --- | ---: |
| ordinary | 80417313994477797522564382720 |
| mixed | 1743207614944464209405870080 |

The full weights are in the transcript. Consequently the weighted maximum row norm (diagonal similarity by the repeated weights) of $G-hh^\dagger-I$ is strictly less than 1. Hermiticity gives $G-hh^\dagger\succ0$, hence the anchored Gram is positive definite. This checks all directions in the two indicated matrices, not just selected scalar inequalities.

## 4. Independent contraction controls and explicit limitation

**Computer-assisted exact.** [Control script](controls_gpt63astra_r1.py) and [output](controls_gpt63astra_r1.out). A four-word genuine $T=-i$ vector is generated from $(2,0,0,0,0,2,0,0)$ in cycle positions by taking its signed orbit with the character phases. This unnormalized test vector is not AME. Directly applying the swaps, caps, cups and turns to its sparse coefficients and taking inner products agrees with the signed path contraction in 700 cases per family, including 149 nonzero imaginary mixed values and 41 zero-trace mixed loops. This tests the diagram convention independently of the formal sewing assignment.

For all unshifted free entries in the representative rows with loop multiplier one, the script tests both signs on all triples of the first ket in either half: 4,064 ordinary and 3,232 mixed instances pass exactly. **A stronger test cuts this assignment.** Instead mark source ports $(0,1,10)$ in flattened zero-based indexing (positions 0 and 1 of ket 1, position 2 of ket 2), using $E_-$. In the ordinary and mixed lists respectively, 65 of 254 and 60 of 202 such rows fail. For example the unshifted seeds with zero-based indices $(0,208)$ give in both families the alternating sum

$$
\frac{376712317267753}{160000000000000000000}\ne0
$$

including the $1/8$ from the three projections. This is an equality residual at one chosen formal completion, **not a Farkas certificate**. Among the next required conditions are cross-vertex rank-two rows of this kind with their free decorated coordinates varied jointly, and positive squares involving more general insertions and cross terms. I have not solved the full hard sector lift or shown that its operator-level support and marginal equations admit any simultaneous PSD point.

Replay from this directory, with the requested interpreter and assertions enabled:

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B .\sector_gpt63astra_r1.py
& $py -B .\controls_gpt63astra_r1.py
```

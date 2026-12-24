# L9 review: `leaf_O2_draft.md` (adversarial verifier)

## Verdict: **minor**. The leaf is NOT closed.

The draft states that it is **partial** (§10: "R3.3, hence `leaf_O2`, is not closed").
I agree with that. The open cells it lists remain open:

- plane alternative 1 with $l>2k$, including $k=1$;
- plane alternative 2 with $l>2k$, $k\ge2$;
- plane alternative 3 with $2\le k<l$.

So under the L9 decider rule this attack **does not close a whole leaf**.

I checked the sub-branch exclusions the draft claims as far as I could step by step. I found no fatal error. A few steps are terse and need the written repairs listed in R1–R6. With those repairs the claimed sub-closures stand:

- **All of R1.3**, so the whole commuting line of leaf_O2:
  - $k=l$ (§§2, 4);
  - $2\le k<l/2$ (§§2–4, 7–8). The draft's own table calls this "proposed".
- **Plane, $k=l$**, for all three alternatives (§5).
- **Plane alternatives 1 and 2, $k<l\le 2k$** (§3).
- **Plane alternative 3, $k>l$** (§6.1 exterior, §6.2 interior).
- **As a consequence, all of R3.2b ($n=l=2$)**:
  - alt 1 there has $k\in\{1,2\}$: $k=2$ by §5, and $k=1$ by §3 since $1<2\le2$;
  - alt 2 needs $l\ge3$, so it does not occur;
  - alt 3 has $k=2$ by §5 and $k>2$ by §6.

## 1. Mechanical screen

I ran both scripts as left by the drafter. Both exited with code 0 and printed no failure lines.

**`leaf_O2_check.g`** (output in `leaf_O2_check.rev.out`):

| Check | Counts |
| --- | --- |
| small groups: scalar actor tests / swaps / fixed pairs / third terms / nonabelian bases | 119040 / 4832 / 22600 / 9156 / 9084 |
| array: marker / early row / interior column / last column | 1400 / 600 / 625 / 175 |
| paired towers: scalar pairs / triangular actors / edges / shifts | 40 / 208 / 216 / 80 |
| short remainders: systems / forbidden coordinates / diagonal checks | 40 / 3261 / 81 |

**`leaf_O2_reverse.g`** (output in `leaf_O2_reverse.rev.out`):

| Check | Counts |
| --- | --- |
| diagonals / nontrivial / interchanges / corrections / nontrivial | 189168 / 768 / 5812864 / 0 / 12288 |
| incidence steps / reverse vectors / surviving prefixes / nontrivial vectors | 84 / 38280 / 44238 / 174 |
| periodic: images / records / intersection sums / erased pairs | 4606 / 120 / 66 / 98 |
| CD: groups / all scalar / joins / strict joins | 55 / 55 / 147 / 90 |

These counts match the numbers the draft quotes. As the draft itself says, the scripts test only local identities and index combinatorics. They certify neither the transport hypotheses nor any intrinsicity claim. Those I checked by hand (§3 below).

## 2. Sources and do-not-cite

The draft builds on:

- L7 §§1–8, as accepted in `L7/leaf_O2_review.md`;
- L6 §2 colour and multiplicity bookkeeping, and L6 §7 path cancellation;
- the L2 §2 fixed-codimension identity;
- CASETREE F13 descent.

It cites nothing from the CONTEXT do-not-cite lists:

- Lemma FF is false and is not used;
- no r12 L6/18/27/Rem 9.1;
- no c4 CJ1, c3 H8.4/C8, H4.3 or H1.4;
- no r7 raw-square lift independence;
- no r10 complementary planes;
- no conditional class-3 power descent;
- none of the refuted H1/H5/H6/H9–H12.

The only class-three statement used is proved directly, in the §2 descent, and is not the conditional power descent. It holds because $\gamma_3(B_m)=\gamma_3(A)$, which is shown in the text. The other two $B_v$ contain $A$ and are isomorphic to $B_m$, so they have the same third term. That term is $\alpha$-stable because $\alpha(B)=F$ and $\gamma_3(B)=\gamma_3(F)=\gamma_3(A)$. I verified this.

## 3. Step checks and repairs

**§2: two flags, (1), (2), corner, class two.**

- The CD-pair bookkeeping, (2) by induction, and the transport through $\alpha(T)\le T\langle u_1\rangle$ and $\alpha^{-1}(T)\le T\langle v_{k-1}\rangle$ check out.
- The corner $[m,s]\in T$ checks out.
- The $\gamma_3$ descent is correct, as noted in §2 above.
- Elementary centres plus class two give central squares. So $\Phi(B_v)\le Z(B_v)$, and intersecting over the tops gives $\Phi(A),[A,s]\le C$.
- §2 ends with an admitted gap ("remove this bit in §4"). §4 does remove it.

**§4: (6), (7), bit elimination, (9), and $k=l$.** I first suspected that (7) was applied to $g_d\notin V_{k-1}$. It is not. The step

$$[g_d,t^2]=c\,c^t=c^2[c,t],\qquad c=[g_d,t]\in A,$$

uses (7) only with $g=t\in V_{k-1}$. It also uses $\Phi(A)\le C\le J_1$.

- The forward shift of $[a_r,g_r]$ has these properties:
  - the $s$-adjustments cost $[F,s]\le C$;
  - the leading $u$-coefficient advances one index per step;
  - $d=k-h\le k-1$, so $u_d$ is internal.

  So $[t^2,g_d]$ pairs with $v_d$ by $z_d$ and lies outside $J_1$. That is the contradiction. Correct.
- The $k=l$ finish works as follows. Since $x'\in H$, (9) gives $(x')^2\in C$. Then $\alpha(C)\le T$, and the following $k-1$ steps stay in $T\langle u_1,\dots,u_{k-1}\rangle\le A$. So $t^2\in A$, which contradicts the oddness of $t$. Correct.
- **R1 (minor).** "$[a_0,x]\in K_x-C$ is moved by $m$" uses the perfect pairing $K_M/C\times K_x/C\to\langle z\rangle$ from the $\mu=\nu$ paragraph of §2. Cite it explicitly.
- **R1 (minor).** In the (9) paragraph, the "exterior maximum of $G_x$ in $B_x$" step should cite the L7 §1(2) retraction facts.

**§3 and §3.1: the last mixed column.**

- The least-$i$-over-the-array choice, the exclusion of earlier mixed columns, and the case $i\le k$ check out.
- In the short remainder, the coefficient comparison in (5) at indices $\le 2k+L-r\le k+l$ is consistent.
- The long-remainder enlarged record is intrinsic. It is defined from an intrinsic flag stage of $K_v$ and its full image under $G_v$. Its stable part is $\alpha$-stable by the §1 stable-transport remark.
- **R2 (minor).** State explicitly that the flag stage $e$ is a stage of the *unmodified* intrinsic rank flag. Its fixed space and image are then defined in each $G_v$ without choices. This is the point the earlier O2_b review asked to be justified.
- Conclusion accepted: $k<l$ forces the first mixed entry at row $l-k>k$, column $l$. So $k<l\le2k$ is excluded for alts 1 and 2.

**§5: plane, $k=l$, local configuration.**

- The local data $P^\circ,\dots$ are CD members of the original $P$.
- The proofs of §2 through (2) and of the corner use no isomorphism between local overgroups. The class-two descent is **not** reused here, and (11) asks only for $[m,A],[s,A]\le T$.
- **R3 (minor, citation).** The multiplicity bound used in (2), (6) and (12) needs $m_A(c_h)=2$ for the plane path colours $c_h=\alpha^h(c)$, $0<h<k$. The draft never states this. It follows from the L6 §7/§10 cancellation along the colour path:
  - $m_A(c)=2$;
  - $\alpha$ carries the colour multiset of $B$ to that of $F$;
  - so $m_A(c_{h+1})=m_F(c_{h+1})=m_B(c_h)=m_A(c_h)$ while $c_{h+1}\notin\{b,c\}$.

  Add this, together with the §1 rule that multiplicities of $J^*\le J\le A$ are bounded by those of $A$.
- The final transport is correct: $\alpha^{-k}(t)\in xB$, and $[m,(x')^2]=1$ for every $x'\in xB$. So $[y,t^2]=1$, which contradicts $b$.
- Alternative 3 is included. This matches the restricted repair already accepted in the O2_b review: for $k\le l$, §7.1's construction of $s$ uses only the bound, not $b\in E$.

**§6: alternative 3, $k>l$.**

- The O2_b review's objection was about a start in $L_k\setminus L_{k-1}$. It does not affect this argument. The rank-one pairing at $j+k$ comes from the pre-contact induction of L7 §7.1, which uses no numerical bound.
- The odd $t$ exists. Use $D^*_{j+l-1}\cap L_{l-1}=0$, $\dim D^*_{j+l-1}\ge n-l+1$, and $L_l\cap Q_0=L_{l-1}$, valid because $l-1\le k-1$. These give a vector of height $l$, and such a vector is odd.
- I verified the following computation in detail. Write $x=a'x'$ with $a'\in B$. Using $[v_d,a']\in K_M\cap K_N$, (10) and $[T,B]\le\langle z\rangle$, I recomputed $[v_d,(x')^2]\in[v_d,x^2]\langle z\rangle$.
- Transport by $\alpha^l$ gives $z_d=\alpha^{-l}(b)$ with $d=k-l\ge1$. This is outside $\langle z\rangle$. Contradiction, correct.
- §6.2, the interior case: the triangular relation (15) and the "scalar on all of $B$" claim are consistent. $J\,U_{h-1}=B$ follows by the index count.
- R3 applies here too: §6.2 explicitly uses "multiplicity two in $B$".

**§7: (14).** Accepted for the commuting line ($b=p\in E$). $[C,Q,Q]=[C,S,S]$ is intrinsic and $\alpha$-stable, which gives $[C,Q]\le R$.

**§8: R1.3, $2\le k<l/2$.**

- **§8.1.** The jump rule is intrinsic *provided* "records of strictly later steps" means records of the intrinsic flag. The selection then uses only intrinsic data.
  - The nil part kept is exactly heights $h\le i$, because $z_{h+k}$ is recorded later iff $h+k\in(d+w,l]$.
  - **R4 (minor).** Expand the one-line claim that mixed qualifying images have zero stable contribution, and that the kept set spans $L_i\oplus S'$ with $f(S')=S'$. The set of qualifying vectors meeting a sum is not obviously closed under addition, so say "span of".
- **§8.2–§8.3.** I checked the bit and coordinate induction in (21):
  - the index bound $l-r>k+a$ needs $l>2k$;
  - $z_{a+k}$ is excluded by independence because $a+k<l$;
  - $z_{k-j}$ is available only at $a=k-j$;
  - the $r_h$ coefficients are invisible to $D_l$.

  This gives (20) and §8.3. The normalisation of $t^2/u_k'$ into $X$ via $U_{k-1}=T\langle u_1,\dots,u_{k-1}\rangle X$ and $[m,u_0]=z$ is fine.
- **§8.4.**
  - The equal-order step $\Phi(B_v)+\text{record}=J$ is valid. The record is common-intrinsic, $\Phi(X)\le\Phi(B_v)$, and $\Phi(B_m)\le J$.
  - **R5 (minor, exposition).** In the recurrence's "no such $h$" case, the stated "same iteration shows $z_0\in\alpha(J)$" is obscure. The correct argument is:
    - $w=\alpha^{i-1}(d_*)\in J$, since all shifts stay at indices $\le b_*$ and $\alpha(J_0)\le J_0+\langle z_{k+1}\rangle$;
    - $\alpha(w)=z_0+(\text{indices }1,\dots,l+k-1)\in\alpha(J)$, and $\alpha(J)\ni z_1,\dots,z_{b_*+1}$;
    - so $z_0\in\alpha(J)$, hence $J\le\alpha(J)$, and the two are equal by orders.
  - In the other case ($h+i>b_*$, which forces $h>2k$), the top new term $z_{h+i}$ is expressed through $z_0$, $J_0$ and lower terms, because $i+2k-1<h+i$. So $J+\langle z_{b_*+1},\dots,z_{h+i-1}\rangle$ is $\alpha$-closed. Correct.
  - The final square iteration $g_a^2\in Z$ with costs in $Z$, giving $t^2\in C$, is correct.
- **R6.** The §10 table labels this row "Proposed exclusion". With R4 and R5 added it is a proof. Relabel it.

**§9: alternative 3, $k<l$.** These are necessary conditions only, and no closure is claimed. I did not certify the restrictions (23), §9.1 or §9.2. So the open alt-3 cell is listed below **without** them.

## 4. Accepted and remaining cells

**Accepted (subject to R1–R6):**

- R1.3: $k=l$ and $2\le k<l/2$. That is all of R1.3, using the L7 range $k=l$ or $2\le k<l/2$.
- Plane, all alternatives: $k=l$.
- Plane alternatives 1 and 2: $k<l\le2k$.
- Plane alternative 3: $k>l$.
- All of R3.2b.

**Still open (leaf_O2 not closed):**

- R3.3 alt 1 (no maximum projects onto the plane, $E=\langle c,b\rangle$): $l>2k$, including $k=1$. The first mixed entry is at row $l-k$, column $l$ (§3).
- R3.3 alt 2 (whole plane, $b\in E$): $l\ge3$, $2\le k$, $l>2k$.
- R3.3 alt 3 (whole plane, $b\notin E$, one tight line): $2\le k<l$, $l\ge3$. The draft's §9 restrictions are unreviewed here.

No Lean change is warranted: the Skeleton sorry `leaf_O2` stays.

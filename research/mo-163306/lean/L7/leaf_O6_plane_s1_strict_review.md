# Review — L7 `leaf_O6_plane_s1_strict` draft (adversarial verifier)

**Verdict: accept (for the claimed sub-branch closures).** The draft
does **not** claim to close the leaf, and it does not: the leaf stays
open (Skeleton `sorry` remains). Every sub-branch closure it does
claim (Theorems 1–4 and the Ptop size bound of §2) checks out. Two
justification sentences should be repaired; the repairs are given
below and do not change any conclusion.

## 0. Mechanical screen

* Reran `L7/o6strict_quadratic.g` (output saved as
  `L7/o6strict_quadratic_review.out`). No assertion failures. Output
  matches the draft's §7 exactly:
  `fixed, mixed, line [1720,1089,397] [1720,11,8] [516,492]`,
  `UT4 mixed identity passed`,
  `slope and restriction [3318,6,60,63,3690,1938]`,
  `complementary actions [964,4,802]`.
  These are local identity screens on sampled normal subgroups and
  small subsets, not exhaustive searches or witness searches.
* Independent reviewer screen `L7/review_o6strict_score.g` (output
  `L7/review_o6strict_score.out`): for nonabelian groups of order
  16, 32 and a sample of 64, every abelian normal $B$ with
  $[G:C_G(B)]\ge4$, and $\varepsilon=1,1/2,1/3$, the weighted score
  $\sigma(J)=|J|^{1+\varepsilon}/[B:C_B(J)]$ over **all** subgroups of
  the action quotient: maximizers closed under join and meet (540
  instances), restricted maximizers in index-two subgroups lie in the
  global greatest maximizer (1548 checks). No failure. (The tight
  absorption and tight-join checks were vacuous on this sample since
  the sampled actions do not satisfy the CD fixed-index hypothesis;
  those steps were checked by hand.)

## 1. Citation audit

Inputs used: L3 `leaf_O6` §§1,8; L4b review §§3,5; L5 §§1–6
(rechecked §2.1: $Q_M$ noncyclic, $|Q_M|\ge8$ via §2(1)/§2(2) giving
$4\le[E_M:H_M]<|Q_M|$ as used; $\Lambda\le T$; L5 §§3–4 exclude cyclic
$\Lambda/U$ of order $\ge4$ and $[\Delta:U]\le2$, combined with the
accepted L6_b $[\Lambda:U]=2$ closure); L6 weight formula and the
Ptop/Pstrict split; L6_b §§2–4 ($E_X,V_X,J_X$ rule, $J_M\ne J_N$,
second-centre obstruction, abelian-action $B_DH_M\le E_M$, line
comparison). All accepted. No do-not-cite item is used (no H4.3, H1.4,
C8, CJ1, raw-square lift independence, r12 lemmas, conditional
class-3 descent). Descent is only F13 on intrinsic subgroups in $D$.

## 2. Step-by-step check

**§2 (3) fixed-index bound** $[K:C_K(J)]\ge2|J|$ for nontrivial $J\le Q$:
correct (the preimage strictly above the CD top with its centralizer
cannot be a CD pair at the maximum).

**(4) line comparison** $C_B(J)=C_{B_i}(J)W$, indices preserved,
$[C_B(J),N]=[C_{B_i}(J),G_i]$: correct (as in L6_b review).

**§1 "two $h_i$ may be chosen in $M$"**: correct; for $j=2$ an odd
$h_i$ forces $z_i=z$ via $u\in U\le B$, so at most one line is odd.

**(6), (7)** $C_C(B_D)=T_0$, $C_B(T)=B_0W$ for $a>k$; and
"$x\in[B,N]\cap D$ with $\{[x,d]\}$ in a line $\Rightarrow x\in H_M$"
since $[x,C]\subseteq\{[x,m]\}$: correct.

**Theorem 1** ($a>1$, $(h/n)^{\log_2 a}>n$ impossible). Supermodularity
of $\sigma$ from $|J_1||J_2|\le|J_1\vee J_2||J_1\cap J_2|$ and
$|C(J_1)||C(J_2)|\le|C(J_1\cap J_2)||C(J_1\vee J_2)|$; hence a unique
greatest maximizer, which is intrinsic. Tight-subgroup absorption when
$|A_0|^\varepsilon\ge2$ and restricted-maximizer-inside-global both
follow. Tight subgroups $A_M=H_ML/H_M$ (order $4a/j$, fixed $IU$) and
$S_N=HF/H$ (order $a$, fixed $IW$) verified; the correspondence (10)
through $FL\le D_1\le D$ with equal relative scores verified;
$C_I(D)=I\cap U$, giving $\sigma(Q_M)/\sigma(A_M)=n^{1+\varepsilon}/h$.
Choice of $\varepsilon$ and the inequality are correct. Descent
$[V,M]=[V',N]$ in $D$, nontrivial, for $j=4$ directly and for $j=2$
through an odd lift ($V'=W(V'\cap V)$, $V=U(V'\cap V)$): correct.

**Theorem 2** (Pstrict needs $n\ge4$). $n=2$ leaves $j=2$, $a=2$,
$h=4$, $|Q_M|=8$ (using L5 §2.1). $V_M=\Lambda=I$ (two tight order-4
subgroups would give a tight join $Q_M$, but $[C:U]=32\ne16$).
Case $S_N\le A'$: $A'=Q_0$ contradicts sizes; otherwise odd lift
forces $J_M=J_N$, contradicting L6_b. Case $S_N\not\le A'$:
$B=I'\cdot IW$, and $I'/W=(I'/W)^2[I'/W,N]$ is impossible.
*Repair:* the draft's reason for $(IW)^2\le W$ should read
$(IW)^2\le B^2\cap IW\le I'\cap IW=W$, using $B^2\le I'=V_N$; the
conclusion is unchanged.

**Theorem 3** ($n=2$, $k=j/2$, Ptop). $T_0=IU$, $|A|=2d$ of index 2;
$Q_M$ nonabelian (else $\Lambda\le IU$, $[IU:U]=2$, excluded); $d\ge4$.
Eligible subgroups are intrinsic and transfer along lines;
$Y=[I,D]$, $Y'=[I',N]$ lines; (11) $[C,Q_M']=[C,[B_D,D]]\ne1$;
plane conclusion. §5.1: both $Q_0$ nonabelian (mixed commutator
differences in $YY'$) and $Q_0$ abelian ($Y'\le Y$, contradiction)
are correct. §5.2: $j=2$ by uniqueness and odd-lift descent; $j=4$:
*clarify* that "$T'$ centralizes both" means $T'$ is central in
$Q_N=A'S_N$ ($T'\le A'$ abelian and $[T,F]=1$); then $T$ fixes
$[B,N]$ (differences in $I\cap I'\le W$),
$[B,Q_N']\le[B,N,N]\le YY'$, and the unique eligible $S_N$ gives the
descent $[IU,M]=[I,D]=[IW,N]$. Correct.

**Theorem 4** (Pstrict, $a=n$). $h=2n$, $[C,B]\le R$, $k>j/2$, split
$Q_N=A'\times S_N$. $\sigma(A_M)=\sigma(Q_M)$ maximal; no tight
subgroup of order $>4a/j$; $j=2$ uniqueness; $A'\cap S_N=1$ via (10)
or odd-lift descent; $j=4$ selection non-circular; $I'\trianglelefteq P$;
$C^2\le T_0$, $B^2\le B_0$; the selection condition
$[VK^2[K,J]:V]\le2k/j$ is intrinsic, line-preserved ($B^2=B_i^2$) and
holds for $A_M$; $4\le[\Lambda:U]\le2k^2/j$ kills $k=j/2$. Correct.

**§2 Ptop size remark** $|Q_M|\ge16$ from $[C:U]=2|Q_M|$,
$[C:V_M]\ge8$, $[V_M:U]\ge4$: correct; yields $an\ge8$ ($j=2$),
$an\ge16$ ($j=4$).

## 3. Status

Closed sub-branches (accepted): Theorem 1 range in both partial rows;
Pstrict with $n=2$ (both projections); Ptop $n=2$, $k=j/2$; Pstrict
$a=n$, $k=j/2$; Ptop with $|Q_M|<16$. Remaining open rows are exactly
the draft's §8 table (S2-full, S4b-full, S2/S4b-partial.Ptop,
S2/S4b-partial.Pstrict with the listed conditions). The leaf remains
open; no existence claim is made.

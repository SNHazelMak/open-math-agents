# L6 review of `leaf_O2_draft.md` (adversarial verifier)

**Verdict: minor.** Every closure the draft claims is correct, with
one small gap in §3 that is repairable in a few lines (fix given below).
The draft calls itself a *partial* proof. The leaf as a whole is
**not** closed: rows with $\xi\in Q_0$ remain in R1.2b, R1.3, R2.3
($l\ge3$), R3.2b and R3.3.

## 1. Mechanical screen

I reran all three GAP controls the draft left. Outputs are in this
directory as `rev_O2_*.out`. None produced an assertion failure or
error.

| script | scope | result |
|---|---|---|
| `leaf_O2_screen.g` | groups of order 8–64. Checks: transposed CD covers have equal commutators; maxima lie in the CD top; retraction to $F$; scalar actor; independent actor; plane enlargement | counts `[2,12,2,4,2,0,0]`, `[4,24,3,5,3,0,0]`, `[13,4320,31,136,31,0,144]`, `[111,15756,110,312,95,168,288]`; `done` after 262 s |
| `leaf_O2_transfer.g` | orders 8–64. Checks: square identity; commuting identity; $\Lambda$ labels; fibres of (2); positive and non-involutory cosets; $\Delta$ inclusion | all four orders completed; `done` after 119 s |
| `leaf_O2_shift.g` | iterated transport model with $|E|=32$ and $P=E^{k+1}$, $k=1,2,3$ | maximum counts $[6]$, $[36,6]$, $[216,36,6]$, matching in both exit modes |

Small groups cannot realise the hypothetical minimal counterexample.
So these screens are sanity checks of the general lemmas only, not
evidence for the case analysis.

## 2. Sources and the do-not-cite lists

The draft cites the following:

* L2 §§1–3a: the setup; C1 (Q is elementary or $\xi\in\Phi(Q)$); the
  $q=2$ facts ($Q$ elementary, $H\cap D=A$, odd squares lie in
  $F\setminus A$); the fixed-space formula $c(f(S))=c(S\langle\xi\rangle)-2$;
  and C3.
* The L4b Lemma Z facts.
* CASETREE F13 (quotient descent).

All of these were accepted in earlier rounds. None of the
do-not-cite items appears:

* r12 Lemmas 6, 18, 27 and Rem 9.1;
* c4 CJ1;
* c3 H8.4 and C8;
* cosci H4.3 and H1.4;
* refuted H1, H5, H6, H9–H12;
* r7 raw-square lift independence;
* r10 "complementary planes lift";
* the conditional class-3 power descent.

The draft also avoids two pitfalls flagged in earlier reviews: the
false claim $C\le A^*$ (b-review), and the unjustified "$Z\subseteq E$"
for $q=4$ from L5.

## 3. Section-by-section check

**§2, chain colours: correct.**

* The CD lattice is modular, since its members permute.
* Transposition is elementwise: $[yu,b]=[u,b]$ when $[y,b]=1$. So a
  cover and its dual have equal index and colour.
* $S_X$ is intrinsic, because $[X^*,X]=\mathrm{CD}(X)$.
* Observation 1 holds without centrality of $b$: $C_X(a)$ has index at
  most 2, via the orbit $\{a,ab\}$.
* Observation 2 holds: $L/X^*$ is elementary, since $[L,L]\le\langle
  b\rangle\le X^*$.

**Eq. (1): correct.**

* $S_B=S_A\langle z\rangle$ and $S_{B_v}=S_F\langle z\rangle$.
* The colours of $[A,F]$ lie in $C$. For $q=4$ this is because $F$
  acts trivially on $K_M/C$.
* $z\in S_F$ would give $S_B=S_F=S_{B_v}$, which is a valid F13
  descent.
* $p\notin S_A$ and $\langle z,p\rangle\cap S_A=1$.

**§3: correct, with a MINOR gap.** The following steps are fine:

* maxima lie in $H$, via $(I\cap H)C$;
* $I_A=(I\cap A)T$;
* self-centralising maxima, by the common square rule (an F13
  descent otherwise).

The gap: in "each $B_v$ contains a maximum outside $F$", the step
"so all maxima of $M$ are in $D$" is unjustified when a maximum $I$
of $M$ maps onto $M/D\cong C_2^2$.

*Fix.*

1. Take $i_1\in I\setminus D$ lying in $G_{v_1}$. Then
   $I\cap G_{v_1}=(I\cap D)\langle i_1\rangle$ has index 2 in $I$.
2. We have $I\cap W\le C_W(I)=R$, and $R$ has index 4 in $W$.
3. Since $W=Z(N)\le K_N$ is elementary, $D$ centralises $W$, and the
   fixed hyperplanes meet pairwise in $R$, there is
   $w\in C_W(i_1)\setminus R$ with $w\notin I$.
4. Then $(I\cap G_{v_1})\langle w\rangle$ is a maximum of $G_{v_1}$
   outside $N$, as needed.

**§4, $q=2$ commuting: correct.**

* The exterior maximum projects to $xhA$.
* $z\in E$, since $C_W(m)\le K_M\ne C_W(x)$. Hence $E=\langle z,p\rangle$.
* $[T,\alpha(T)]=1\iff\alpha^{-1}(T)\le A$ (L2 C3).
* $[a,A]=\alpha^{-1}(p)=[[a,x],x]\in E$ contradicts (1).

This closes R1.1, R1.2a (all γ cells) and the $\xi\notin Q_0$ part of
R1.3.

**§5: correct.**

* The projection splits, with $T^{J_0}=T^JW$.
* Every line of $B/A$ is hit by a maximum, and $F$ has maxima outside
  $A$.
* The trichotomy (1)/(2)/(3) is exhaustive. Case (3) needs $\xi\in Q_0$.

**§6: correct (excludes a single tight direction, $q=4$).**

* The hulls $X,Y,Z$ are intrinsic.
* $T_0=X^*$, $Y\cap A=X$, and $Z/X$ misses the line $(Z\cap A)/X$.
* The transport iteration is valid in both branches. In the
  $r_i\ne p$ steps the support is preserved, and a return to $z$
  contradicts $z\notin S_Z$. In the $r_i=p$ step, both subcases give a
  maximum projecting onto the whole plane.

**§7: correct (excludes case (2) for $q=4$, $\xi\notin Q_0$).**

* $E=\langle p,r\rangle$, with exactly one old colour, and
  $m_A(r)=2$ by cancellation.
* §7.1 recursions hold:
  * $V_i=\alpha(D\cap V_{i-1})$ and $F_i=\alpha(A\cap F_{i-1})$;
  * $W_i\le U$ for $i<j$;
  * $U^*=TW_1\cdots W_{j-1}\le U$.
* §7.2: $a$ and $u$ are independent actors that exhaust $L/U^*$
  (Obs. 2 with $m_U(r)\le2$). Then $[a,h_0]\in C$ and $[k,h]=1$ give
  $1=[a,s^2]=r$, a contradiction.

With §§5–6 this closes R3.1, R3.2a (all γ cells) and the
$\xi\notin Q_0$ part of R3.3.

**§8: correct.** This closes R2.2 and the $l=2$ part of R2.3. Note that
rows R2.x already assume $\xi\in Q_0$ (L3 table), so the closure is
complete for those cells. I checked each step:

* **No involution in $xA$.**
  * $\alpha([C,S])\le[C,f^{-1}(S)]$ for $S\le Q_0$: lifts of $S$ in $M$
    may be multiplied by $x\in H\cap M$ to hit either preimage coset,
    and $W$ is central in $N$.
  * "Even modulo $D$": $v_i^2\in C\le D$, and $N/D$ is cyclic of
    order 4 with odd elements squaring into $F\setminus A$, so
    $v_iF\in Q_0$.
  * $L_i\le Q_0$ for $i<l$, and $L_l\cap Q_0=L_{l-1}$. Check: if
    $L_l\le Q_0=\mathrm{im} f$, then $f(L_l)=L_l$, contradicting
    $f(L_l)\le L_{l-1}$.
  * Adjusting by $h$ changes the square by $[h,v]\in\langle p\rangle$,
    and $p\in[C,L_1]$.
  * The induction is sound.
* **$E=\langle z,p\rangle\le R$**: by the §4 rank calculation, and
  $XC=\alpha(E)\le C\cap W=R$.
* **$l=2$ computation.**
  * $t=\alpha(g)$ is odd, since $tF\in L_2\setminus L_1$ and
    $L_2\cap Q_0=L_1$.
  * $[y,t]\in C$ follows from $[K_M,P]\le C$, so $a\in K_M$.
  * $[a,g]=[m,g^2]$ ($K_M$ is elementary abelian). Its image is
    $[y,t^2]=[y,h]=p$, because $C_T(h)=K_N$: it is a hyperplane
    containing the index-two subgroup $K_N$. Hence $[a,g]=z$.
  * $[t,d]\in(H\cap D)\langle p\rangle=A$, since $P/H\cong N/(N\cap H)$
    is abelian.
  * The operators $t,d$ commute on $T$ and $[y,d]\in R$. This forces
    $[a,x]=1$, so $a\in C$. Hence $z\in XC$ and $XC=E$.
* **General finish.**
  * $Q=L_l\oplus f^l(Q)$ (Fitting decomposition).
  * The inclusions $\alpha(J(fv))\le J(v)$ are equalities on cycles,
    by order counting.
  * $c(\xi)=2$ follows from the L2 formula with $S=1$. Then
    $c(S\langle\xi\rangle)=c(S)+2$ gives $C=C^S+C^\xi$, so
    $J(\xi s)\supseteq[C^S,\xi]=E$.
  * Hence every order-four image $J(v)$ with $v\notin S$ equals $E$.
    So the subgroup generated by all order-four line images is
    $\alpha$-stable, and it is nonzero because it contains $J(\xi)=E$.
  * In each $G_i=NB_i$ we have $[K_i,nb]=[C,n]$: $B_i\le H$
    centralises $C$, and $W\cap K_i$ is central. So the rule "the
    subgroup generated by the order-four commutator images $[K,g]$" is
    isomorphism-invariant. Its values on $M$ and $N$ coincide, because
    $\alpha$ fixes it.
  * It is $P$-normal, which gives F13 descent.
* **Presentation note.** "Sum of all rank-two images is the preceding
  stable sum plus $E$" should read "generated by the *order-four*
  images". That reading is what the intrinsic rule uses, and under it
  the claim is exact. This is a wording fix only.

**§§9–12: reductions only, not counted as closures.**

* §9:
  * the injection (2) and the $\Lambda$ inclusions are plausible and
    GAP-screened (`fibres`, `delta`);
  * the final cardinality argument is legitimate, since $\Delta(B_v)$
    is defined intrinsically from $B_v\cong B_{v'}$ and
    $z\notin\Delta(F)$ by $z\notin\Lambda(F)$.
* §§10–12 refine the residual cells. I did not certify them line by
  line. The residual constraints derived from them (contact cases, the
  §12 injection, "$E=\langle z,p\rangle$ on all line rows") should be
  treated as **unverified refinements** until a later review accepts
  them.

## 4. Accepted closures

* R1.1
* R1.2a: all L5 γ cells
* R1.3 with $\xi\notin Q_0$
* R2.2
* R2.3 with nil index $l=2$
* R3.1
* R3.2a: all L5 γ cells
* R3.3 with $\xi\notin Q_0$

The §3 fix above is required for all of these.

## 5. Residual (open) cells

Each residual cell has $\xi\in Q_0$. The draft's §13 refinements are
given in brackets and are unverified.

* **R1.2b**: $q=2$, commuting, $n=2$. [$l=2$, $E=\langle z,p\rangle$;
  §11 exterior contact, or interior contact with $j>2$.]
* **R1.3, $\xi\in Q_0$**: $q=2$, commuting, $n\ge3$. [Same contact
  alternatives, with $j>l$.]
* **R2.3, $l\ge3$**: $q=2$, noncommuting, $n\ge3$, $E=\langle
  z,p\rangle$, $xA$ involution-free. The last two conditions are
  verified in §8. [Plus the §12 injection $H/F\hookrightarrow C/E$.]
* **R3.2b**: $q=4$, $n=2$. [The three §10 contact alternatives.]
* **R3.3, $\xi\in Q_0$**: $q=4$, $n\ge3$. [The same alternatives; only
  Case II with different colours if $Q$ is non-elementary.]

# L9 adversarial review — `leaf_O4_strictEven_partialLarge`

**Verdict: minor, as a split only.** Both claimed exclusions check: **exp8**
and **nc-Ω-α1 ∩ A**. The latter was already implicit in L7 §5.3.
The whole Lean leaf remains open. Delete the unsupported exponent-eight
bound on A. Two of the eight listed residuals also disappear immediately
by the draft's own Lemma 2; six remain below.

## 1. Mechanical screen

* Reran `L9/l9_exp8_check.g` with GAP 4.16.1: `[1999,0]`, no `DFAIL`
  lines (those are printed separately, not counted). This checks the
  centralization and derived-subgroup assertions, not the full theorem.
* Reran `L7/leaf_O4_strictEven_partialLarge_b_check.g` completely:
  all vectors agree with the L7b review, no assertion errors. In
  particular the radical vector was `[99,42,32,276,0,389744,32]`,
  finish `[0,214]`; the separate strict-derived control gave
  `[1024,256,4,2,2]`.
* Independently tested nonabelian SmallGroups of orders 16, 32, 64
  and the 13 order-128 groups 437–445, 2022–2025 with elementary
  centre $U$, using normal abelian $B$ containing $U$. For the 2,324
  Ω-equality pairs, $E=\{b:b^2\in U\}$ and $B_0=SE$ always held;
  333 had index two, nine had noncyclic $S/U$. In chains
  $M>H>D$ of successive index two with $B\not\le H$, $S\le D$,
  $\Phi(M)\le D$ and $[B:B\cap D]=4$, the index-two implication
  passed 588 trials. For class at most three with $E<B$ and an
  exterior $b_0\in E$, testing lifts outside $\langle T,b_0\rangle$
  gave 5,952 checks of $X_2=\Phi(D')Q_b$ and $\Phi(D')\le K$,
  including 4,224 with $Q_b\not\le K$. These are trials, not counts
  of distinct markings.
* To test the noncyclic index-two case directly I rebuilt the L7
  review's $C_8\times C_4\times C_2$ module, with operators
  $(a,b,c)\mapsto(a,a-b+2c,c)$ and simultaneous inversion of the
  first two coordinates, taking $T=S$. The orders of
  $M,B,S,U,E,B_0,ET$ were $256,64,16,4,32,32,32$; $E\not\le T$.
  The extra exponent-four cut below passed 1,402 Ω-equality pairs
  through order 64. None of these local controls is a witness.

No Lean replacement is proposed.

## 2. Hypotheses and sources

`Skeleton.lean` supplies minimality and $MN=P$ via `Branch`/`Safe`,
the rank, plane, $b=s=1$, strict weight, $j=2$, $e\ge8$, and the
separate row $2a<e,\ k\ge2$. Thus L3 §1 gives $n=e/(2a)>1$ and
$a\ge k>1$. The two L7 residual lists in `CASETREE.md` are the
correct starting point; neither L7 review certified all L7b filters.

The ambient results used agree with `aletheia/CONTEXT.md`: Case 2
and its quotient (round 1), intrinsic descent (round 2 Lemma 10),
the centralizer/centre facts (round 6 and minimum-witness c2 H2.5),
non-escape and CD equality (c4 H3, H2.1). F4 also follows directly:
if one line has no exterior involutions, none does by equal counts;
all involutions of $M$, hence of $N$, are then in $D$, and the
subgroup they generate is common in all five groups, contradicting
minimality. F14 is not needed. The CD arithmetic and quartic lemmas
are local proofs in the cited files, not standalone assertions of
`CONTEXT.md`.

In detail, the rank-one fixed spaces in $W$ equal $R$ on all lines
by equality of line centres and $C_P(N)=Z(N)$, initially taking
elementary centres. This proves the draft's unnamed “F-fact”:
every exterior lift moves every $w\in W-R$. With the L2 setup
and L3 §§1–2, the optimal pairs $(H,B),(J,C)$ are ambient, with
$B,C$ abelian normal. Intersecting the first pair with $D$ and
adjoining $W$ on both sides gains two on each side, so strict
weight and $[H:F]=4$ force $[B:T]=4$, hence $M=DB$. The resulting
pair $(FW,TW)$ is optimal in $D$. For $a>1$, strict nonoptimality
above $J$ gives $|C_C(F)|<4|I|$; it contains $IW$ of order $2|I|$,
so equals $IW$. Thus $Z(N)=Z(P)W$, and $Z(M)=Z(P)U$ by orders.
All line centres equal $Z(P)$, so their common centre-square subgroup
descends unless trivial. This justifies using the full elementary
centres. Also $Z(D)\le TW$ and $C_T(D)=U$ give $Z(D)=UW$;
$J\le V$ gives $Z(V)\le C_C(F)=IW\le D$, hence $Z(V)\le UW$.
The L3 §3 obstruction $ET<B$ applies, since otherwise
$\Phi(M)=\Phi(D)(Z(M)\cap\Phi(M))$ and $Z(N)\cap\Phi(D)\le Z(M)\cap\Phi(D)$
force $\Phi(N)\le D$ by orders, impossible modulo $D$.

No banned step is needed: in particular not the r13 O4 exclusion,
the unconditional version of the r8 class-three power descent, H8.4,
the r12 transfers, raw-square invariance, FF, or the unverified L6
§5a. No isomorphism is required to preserve $D$.

## 3. Exponent-eight proof, including the L7b dependencies

1. **(6)–(7).** In class at most three, $\gamma_3(P)$ is central
   elementary and $P'$ abelian. Thus commutator squares are central
   and biadditive, $[x^2,g]=[x,g]^2[x,g,x]$ is central elementary,
   $\Phi(P)$ is abelian and $x^4\in R$. Squaring the product-square
   formula gives $(xy)^4=x^4y^4q(x,y)$. Here the fourth-power
   subgroup agrees with $\Phi(\Phi(Y))$; do not assume this for
   arbitrary class. With $b_0\in E-T$, both $b_0D$ and $t^2D$
   have the fourth-power counts of $D$. A line involution on another
   direction is $bdt^{2i}$ since the cyclic coordinate is even;
   hence $(bd)^4=1$. Thus $M$ has more fourth roots of unity than
   $V$, forcing an odd order-four $t$ in $N$. This gives
   $K(N)=KY_2$, and the same involution argument on every direction
   gives $K(M)=KX_2$. Only the $E$ version of the fibre argument
   is needed.
2. **(8) is independent of alignment.** If the two products equal
   $K_1$, the line products are $K_1\langle r_b\rangle$,
   $r_b=q(b,t)$. A zero exterior class gives equality on all lines
   and descent, or exponent dividing four. Otherwise $r$ injects
   $B/T$ modulo $K_1$ and $r_{b_0}=[b_0^2,t]=z$. In the L7b §4
   intrinsic $\mathcal E$ test, a passing member of $V$ on a strong
   line passes on the weak one since its square lies in $\Phi(D)R$
   and $q(b_0,V)=1$. For odd $n$, $q(n,b)$ outside $K_1$ forces
   $q(n,N)=1$ if $n$ passes, hence $n^2\in W\le D$, impossible;
   $(bn)^4$ is outside $K_1$ too. For even $n$, passing $bn$
   forces $q(bn,V)=1$ and $(bn)^2\in Z(V)\le UW$, so its
   commutator with $t$ cannot represent the strong class. This
   leaves a strict count deficit since $b_0$ passes on the weak
   line. Thus $K(M)\ne K(N)$ and $Y_2\not\le K$.
3. **L9 §1.3 and (9).** $B=\langle T,b,b_0\rangle$ for a strong
   lift. Its internal $q$ vanishes, the weak slot vanishes on $D$,
   and $T\le D$, giving exactly $X_2=\Phi(D')Q_b$. Formula (6)
   gives $\Phi(D')\le K$. Hence $Q_b\le KY_2$ would contradict
   (8) by equal orders. The strong line's $\Phi(G_v')$ therefore
   escapes $KY_2$; the weak one's is $Y_2\langle r_{b_0}\rangle$
   with $r_{b_0}\in\langle z\rangle$. Equal orders give index two
   over $Y_2$ on each line. Both strong values contain $X_2Y_2$
   and hence equal it. Their $r_b,r_{bb_0}$ multiply to
   $r_{b_0}=z$, proving $z\notin KY_2$ and $u=b_0^2\in U-R$.
4. **(9a).** An odd radical member would imply $Y_2\le K$.
   Every line has $\Phi(G_v')>Y_2$, so $q(b,N)\not\subseteq Y_2$
   and no exterior element is radical. On the weak line the radical
   contains $\mathcal R(N)\le V$; equality propagates to every
   line. Thus $D_q=\mathcal R(N)\cap D$ annihilates $P$ under $q$,
   $[\mathcal R(N):D_q]=2$ via $t^2$, and
   $\mathcal R(M)=\langle b_0\rangle D_q$ by orders. Equal involution
   counts outside the common subgroup $D_q$ give an involution $b_0d$
   with $d\in D_q$.
5. **L9 §1.2 and (11a).** The commutator map into $U$ is a
   homomorphism killing all squares of $M$. In particular $b_0$
   fixes $\Phi(M)R$ and moves $W-R$. In L7b's notation $a_0=1$
   because $u\in U-R$ is a square. The order ratio
   $|\Phi(M)R|/|\Phi(N)R|=2^{1-b_1}$ follows by comparing intrinsic
   centre intersections. The missing $t^2$ and, if $b_1=1$, the
   missing member of $W-R$ are independent modulo $\Phi(M)R\le D$.
   Thus the projected dimension of $\Phi(M)$ modulo $\Phi(N)R$
   is at least two. If $\bar u=0$, the weak line projects to at
   most one dimension, hence so do all lines since $R$ is their
   centre. Adjoining $b_0$ to $\langle D,b\rangle$ adds only
   $\bar U=\langle\bar u\rangle$ to the projected Frattini subgroup,
   a contradiction. Therefore $A\cap U=A\cap R$.
6. **Finish and L9 §1.1.** On the weak line $[b_0,t]^2=z\notin K(N)$
   excludes odd powers of $[b_0,t]$ from involutions in
   $\Phi(N)U\langle[b_0,t]\rangle$. Thus $\mathcal H(G_0)=\mathcal H(N)$
   since $U$ centralizes $V$; inclusion and orders give equality on
   all lines. On a strong line $\Phi(M)\le\Phi(G_v)U$, and taking
   involutions respects this bound since $U$ is elementary and
   centralizes $\Phi(P)$. Dropping $b_0$ by §1.2 gives
   $\mathcal H(M)\le\mathcal H(G_v)=\mathcal H(N)$, equality by
   orders. Since $\Phi(M)\le D_q$, this gives
   $[t^2,D_q]\le\mathcal H(N)=\mathcal H(M)\le D_q'$ and
   $\mathcal R(N)'=D_q'$. The involution $b_0d$ gives
   $[b_0,d]\equiv u\bmod R$ since $d^2\in A\cap U$. The quotient
   by the square subgroup has exponent two, hence is abelian, so
   $D_q'\le D'\le A$. Consequently $[b_0,d]\in U-R$ strictly
   enlarges $D_q'$ in $\mathcal R(M)'$, impossible by isomorphism.

## 4. Cross-cut and corrections to the residuals

**Lemma 2 checks.** Read “an involution” as “of order dividing two.”
For $b^2\in U$, normal abelian $B$ gives $[b,d]^2=[b^2,d]=1$,
so Ω-equality puts $[b,d]$ in $U$. Conversely $e\in E$ implies
$e^2\in C_B(D)=U$. Removing an $S$-square gives $B_0=SE$.
If $E\le T$ this has index at least four, excluding α1 ∩ A.

**Additional cut.** If $\exp P\mid4$, every square of $B$ belongs
to $\Omega_1(S)$. Under Ω-equality this gives $B_0=B$ (indeed
$E=B$), excluding **α1 ∩ C and α2 ∩ C**, irrespective of class.

**Do not impose line 199 on A.** L7b §2.1 only gives the uniform
bound $\exp P\mid8$ for $E\not\le T$; its proposed general bound
depends on $\ell$ and was not certified by the L7b review. For
clarity, the weak-lift bound follows directly: for $n\in N$ let
$\rho$ be its conjugation action on additive $B$. Then
$(1+\rho^4)b_0\in U$ since $n^4\in D$ and $2b_0\in U$.
As $\rho^2$ fixes elementary $U$, $1+\rho+\rho^2+\rho^3$ kills it.
Thus $(b_0n)^8=n^8$ (use inverse conjugation if collecting on the
other side). The eighth-power subgroup equals that of $N$ on this
line, hence on all lines by inclusion and orders, then on $P$ by
their union, and on $M$ by orders. Descent makes it trivial. The
norm identity passed 7,816 GAP trials on abelian modules of types
$4,4\times2,4^2,4\times2^2$ and all 32 vectors of a length-five
binary Jordan block, including 16 moved by the fourth iterate.
This argument requires an exterior $b_0$ and gives no bound on A.

In §3 replace “is not scalar” by “need not be scalar.” Noncyclicity
alone does not imply nonscalar action: in $D_{16}\times D_{16}$
with $B$ the rotation product, $S=2B$, $U=4B$ and the action on
the noncyclic $S/U$ is trivial. Local models do not rule out every
possible local argument.

**Remaining open cover** (all with the original row and noncyclic
$S/U$; A means $E\le T$, B and C require $E\not\le T$):

| Refinement (a) | A | B: class ≥ 4 | C: class ≤ 3, exponent dividing 4 |
|---|---|---|---|
| nc-Ω-α1 | excluded | open | excluded |
| nc-Ω-α2 | open | open | excluded |
| nc-big | open | open | open |

Class at most three gives exponent dividing eight by (6), so exp8
was the only other weak-lift case. There is no whole-leaf closure.

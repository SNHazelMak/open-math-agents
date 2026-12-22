# P5 — Verifier report 1

**Verdict: correct.** No fatal, serious or fixable defect found. The
only findings are cosmetic.

## What was checked

### Mathematics (line by line)

* §1 cover/fibre product. I checked that $\ker(F\to Y)=[F,N]N^e$, which
  follows from the stated kernel $e(N/[F,N])$ of $N/[F,N]\to R$ together
  with $\exp K\mid e$. Every central extension by $Z$ of exponent dividing
  $e$ therefore factors through $Y$, and $P_\lambda$ recovers it. The
  marked-class parametrisation also checks out: $K$ rows use
  $\operatorname{Hom}(C_k,C_z)$, and the free rows use $C_z/d_jC_z$, which
  matches $|H^2(I,Z)|=|\operatorname{Hom}(M(I),Z)|\cdot|\operatorname{Ext}(W,Z)|$.
  The exact-centre test is lift-independent, and $y\mapsto\lambda[\tilde b,y]$
  is a homomorphism, so testing it on generators is enough.
* §2. The kernel of $\operatorname{Aut}P\to\operatorname{Aut}I\times\operatorname{Aut}Z$
  is the group of shifts $\operatorname{Hom}(I,Z)$ of order $h$ (they are
  injective, hence bijective). This gives $|\operatorname{Aut}P|=hq/l$.
  The mass identity $\sum q/|\operatorname{Aut}P|=g$ follows because the
  centre test depends only on $\lambda|_K$, since the commutators lie in
  $K\times1$.
* §3, the nilpotence and 2-group argument. Nilpotence propagates backwards
  via $\operatorname{Inn}$. Each maximal subgroup contains a central
  involution by a fixed-point count. The shift $\sigma_{L,z}$ is an
  automorphism. An odd-order element of a nilpotent $A$ commutes with
  every $\sigma_{L,z}$, so it fixes every $L$, and the fixed lifting tuple
  of 2-power-size sets then gives a contradiction. All of this is correct.
* §3, inequality (1). If $\alpha\in Z(A)$, then
  $\alpha\sigma_{L,z}\alpha^{-1}=\sigma_{\alpha L,\alpha z}$, so $\alpha$
  fixes each $L$ and each central involution. (In a noncyclic $p$-group
  every element lies in some maximal subgroup.) So $\alpha=1+f$ with
  $f:H\to Z(H)\cap\Phi(H)$, and $f$ kills $H'$.
  * The recursion $d_{m+1}=f(x)+(1+f)d_m$ gives
    $d_m=\sum_{i\ge1}\binom{m}{i}f^{i-1}(f(x))$.
  * Kummer gives $\nu_2\binom{2^l}{i}=l-\nu_2(i)\ge l-i+1$.
  * Hence $\alpha^{2^l}=1$. The proof does not need $A$ to be a 2-group.
* The cycle logic is correct: on any cycle through $P$, $E$ is
  nonincreasing, so it is constant. Therefore $E(\operatorname{Aut}P)<E(P)$
  or $E(\operatorname{Aut}^2P)<E(P)$ excludes $P$ from every cycle,
  including period 1.
* §4 (purity criterion, Hom filter). I checked both directions of the
  odd-coordinate criterion and found them correct. As the author states,
  §4 does not enter the claim.

### Computations (all independent of the author's scripts except for reading PC codes)

| file | content | result |
|---|---|---|
| python parse of `P5_check_*.out`, `P5_check_tower_*.out` | 469 ROW records with distinct codes; per-row counts; $X=233$; A lines exactly cover $X$; $S=112$; all $S$ have B lines; no THIRD lines | matches the table, the orders distribution and the SAME-FIRST distribution |
| `P5_ver1_A{1..4}.g/.out` | For all 469 types: rebuild $P$; check $\operatorname{IdGroup}(P/Z)$ and $Z$; recompute $\lvert\operatorname{Aut}P\rvert$; compute $A$ and $E(A)$ for **every** type (also outside $X$); check (1) | no BADTYPE, BADAUT or INEQ1. All $A$ are 2-groups. $E(A)<e$ for 357, including all 236 non-$X$, so the claimed $E$ drop holds without (1). $E(A)=e$ for 112, which matches the author's set. $\lvert A\rvert$ agrees on all 233 author A lines. |
| `P5_ver1_B{1,2,3}.g/.out` | Recompute $B=\operatorname{Aut}A$ and $E(B)$ for the 112 cases | All have $E(B)<e$. The distribution is $(4,2)$:21, $(8,2)$:73, $(8,4)$:2, $(16,4)$:15, $(32,8)$:1. $\lvert B\rvert$ and $E(B)$ agree with the author. Five $B$ are not 2-groups, e.g. $24576$; this is harmless. |
| `P5_ver1_G.g/.out` | Independent $g$: a Schur cover from `SchurCover` (fp), kernel found by search in $Z(C)\cap C'$, and the commutator-pairing test (not pushouts). Mass $\sum q/\lvert\operatorname{Aut}P\rvert$ uses the recomputed orders. Pairwise non-isomorphism uses a *different* invariant set (element-order census, character degrees, lower central series, $Z(P')$, normal-subgroup census) plus `IsomorphismGroups` on collisions | $g=$ mass in all 21 rows, with the same values as the author. 23 collisions, 0 isomorphic, so 469 distinct types is confirmed. |
| `P5_ver1_ctl.g/.out` | Control of the mass method against the SmallGroups library: 11 pairs $(I,Z)$ with $\lvert P\rvert\le128$, using full enumeration | library mass $=g$ in all 11 cases, including 0-cases |
| `P5_ver1_perm.g/.out` | The six $\lvert\operatorname{Aut}P\rvert=1024$ cases, recomputed via a permutation representation (generic, non-AutPGrp path) | all 1024 |

The completeness argument is the mass certificate: every listed group is
verified, they are pairwise non-isomorphic, the Aut orders are verified,
and $\sum q/|\operatorname{Aut}P|$ equals the independently computed $g$.
This argument is sound, and it is validated on library-checkable controls.

## Findings

1. *(cosmetic)* The claim says "Let $P$ be a finite group …". The count of
   469 is for $P$ with $P/Z(P)\cong I$ **and** $Z(P)\cong Z$ for the listed
   pairs. The claim should state this explicitly in its first sentence.
2. *(cosmetic)* The filter (1) in §3 is not needed for the final result.
   Direct computation of $E(\operatorname{Aut}P)$ for all 469 types
   (verifier run A) already shows a drop for all 236 non-$X$ types. The
   proof of (1) is correct anyway, and stating this redundancy would make
   the claim more robust.
3. *(cosmetic)* Five second successors are not 2-groups, for example the
   sharp example's $B$ of order $24576$. The claim never says otherwise,
   and $E(B)<e$ suffices. Mentioning this would help readers who compare
   with the "tower of 2-groups" language of §3, which concerns hypothetical
   cycles only.
4. *(cosmetic)* The abelian-case "noncyclic" step in §3 is terse. It is
   correct: an abelian noncyclic 2-group has nonabelian $\operatorname{Aut}$.
5. *(cosmetic)* The Relevance paragraph depends on P4's coverage. That
   paragraph is not part of the claim. The 21 pairs match the P4_rev list
   exactly.

No fatal or serious issue.

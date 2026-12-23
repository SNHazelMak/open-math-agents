# Review of `L3/leaf_O8_draft.md` (adversarial verifier, round L3)

**Verdict: accept** (with minor wording fixes listed in §5 below, none of them load-bearing).
The leaf `leaf_O8` is closed: O8b is closed by §2, and O8a is closed in its two
surviving cases, case 1 (§5) and case 2 (§§7–8).

## 1. Mechanical screen

`o8_colours.g` was rerun under GAP 4.16.1 (`gap -q -b`). It exited with code 0 and printed no errors.
Every count matches the draft's table exactly:

| order | groups | covers | merges | cyclic | plane | actions | moved | absence | descents |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 5 | 12 | 4 | 0 | 0 | 10 | 0 | 8 | 0 |
| 16 | 14 | 36 | 12 | 0 | 0 | 24 | 0 | 4 | 0 |
| 32 | 51 | 690 | 428 | 3 | 21 | 44 | 0 | 123 | 0 |
| 64 | 267 | 4378 | 2448 | 4 | 55 | 686 | 0 | 87 | 0 |
| SG(32,6)×D8 | 1 | 210 | 136 | 1 | 15 | 126 | 0 | 1 | 6 |
| SG(32,7)×D8 | 1 | 210 | 136 | 2 | 4 | 84 | 0 | 1 | 12 |

The totals match the draft's text:
- absence instances: 8+4+123+87+1+1 = 224;
- descents: 6+12 = 18;
- action triples: 974.

**Independent spot test.** I wrote a scratch script, ran it and then deleted it. It tested the
§6 claim $(vw)^4=1$ for generators $v,w$ of any two elementary CD members. The cases were:
- all groups of order 32 and 64;
- every 25th group of order 128;
- all of SG(32,i)×D8.

This gave 1,037,615 pairs and 0 failures. The same script tested the elementary action lemma
(conjugation by $J$ preserves the $\sim_a$ class of elementary CD members for central
colours of normalized multiplicity one). It ran 35,488 conjugations with 0 failures. As in the
draft, though, no $J$-conjugation actually moved a member, so this part is weak evidence.

The detector is not vacuous: conjugation by arbitrary group generators did break a class in 4
instances, so the test can see movement when it happens. The §6 lemma itself rests on the hand
proof, which I checked (see §3 below). The GAP tests are local sanity checks, not O8 examples.

## 2. Hypotheses and citations

The draft uses the following inputs:
- **L2 Lemmas 1–6.** These were re-derived in `L2/leaf_O8_review.md` §§1–6, including the
  H2.9 dependency and the linear injectivity giving the central plane $Z=\{z_1,z_2,z_3\}$. They
  give:
  - $H_X=X$ for all six groups;
  - equal $m$;
  - $C_P(D)=S$, $Z(P)=R$, $U\cap W=R$, $\dim S/R=3$;
  - the membership criterion.
- **F13 descent** (round 2 Lemma 10), which is in CONTEXT.
- **$C_P(N)=Z(N)$** (round 6), which is in CONTEXT.

None of these is on a do-not-cite list. I checked that no step assumes an isomorphism
$M\cong N\cong G_i$ fixes $D$ or any named subgroup. Every cross-group comparison uses intrinsic
invariants of the CD lattice:
- coloured label histograms;
- counts of cyclic colours of multiplicity two;
- $j$-values;
- the redundancy count;
- the activity count of multiplicity-one colours.

Every descent applies F13 to a literally common subgroup $J\le D$, defined by
isomorphism-invariant rules.

## 3. Step-by-step audit

- **§0 normal form.**
  - $TA_ix=A_iu=0$, so $A_ix\in R$.
  - After normalizing $A_1x=0$, we get $c=A_2x=A_3x\ne0$.
  - The O8a/O8b split ($c\in\{z_2,z_3\}$ versus $c=z_1$ or $c\notin Z$) is exhaustive.
  - Correct.
- **§1 labels.**
  - Chain independence holds by the diamond/transposition induction in the modular CD lattice.
  - Duality preserves labels.
  - Index-2 covers have labels of order 2, via the bilinear pairing.
  - $C_M(S)=D$ and $C_{G_i}(W)=N$ give the interval identifications.
  - The descent forcing index 2 and even multiplicities is correct.
- **§2 increments.**
  - $d_M=d+\delta_{z_1}+\delta_c$, $n=d+2\delta_e$, $d_{G_i}=n+\delta_{z_i}$, so $n(z_i)=h$ is
    constant.
  - **O8b:** the sum-of-squares changes ($2$ or $4h-4n(e)+6$) cannot agree. O8b is closed.
- **§3 reductions.**
  - All multiset cases check, including $n(e)=j+2$.
  - The redundancy count is valid because $c,e$ are central involutions outside $L$.
  - $L\le R$ follows from $L\trianglelefteq P$, $L\cap S\le R$ and descent by the noncentral colours.
  - The two surviving cases are exactly as stated.
- **§4 cyclic transport.**
  - The downward replacement $(A\cap D)S,(B\cap D)S$ is valid (transposition of
    terminal/initial subintervals).
  - Counting cyclic colours of multiplicity two forces $c$ to be cyclic in $M$.
  - $F\le E\le A$, $BD=M$ and $AD\in\{H_1,M\}$ hold.
  - The three-part label accounting is correct.
- **§5 case 1 ($c=z_1$).**
  - The following hold: $AD=H_1$; $A\cap S=S_1$; $B\cap S=S$; $ED=H_1$; $FD=D$;
    $E\cap D=FS_1$; $b^2\in(A\cap D)w$; $[[y,b],b]=z_1$.
  - **Absence test.** The first non-centralized step yields the optimal pair
    $(C_C(d_0),\langle C^*,d_0\rangle)$. That gives a CD cover coloured in $Z$, which contradicts
    $d(z_i)=0$.
  - **Gluing.** Lifts glue via $C_D(Y_1\cap Y_2)=C_D(Y_1)C_D(Y_2)$.
  - **Contradiction.** From $p^g\equiv p$ mod $Z$, we get $p\in S$, then $p\in UW$, then
    $[p,b]\in\langle z_2\rangle$. This contradicts $[p,b]=z_1$.
  - Correct.
- **§6.**
  - $\ell_a$ is a modular valuation, and $\sim_a$ is a lattice congruence.
  - $j_X(a)=j_D(a)$ holds for non-outer $a$.
  - **Elementary action lemma.**
    - The rewriting $wv=v'w'$ gives $(vw)^4=1$ and $[v,v^w]=1$.
    - The $K$, $Y=K^*$, $B=K\langle v\rangle$ valuation argument is sound.
- **§7 case 2 ($c\notin Z$).**
  - $j_M(z_1)=j_N(c)=j_D(c)$ and $j_M(c)=j_N(e)\le3$.
  - $AD=H_1$, $ED=FD$, $E\cap S=S_1$, $F\cap S=U$.
  - $K_0<Q_0$ is a $c$-cover with $\ell_c(K_0)=0$.
  - Choosing $z_j\notin L$ gives $J\cap L=\langle c\rangle$, so the absence test applies on
    $[S,K]$ and $[Y,D]$.
  - $q\in xF_0$ and $[q,b]=c$, and both survive the $\tilde b$ adjustment.
  - $Q\ntrianglelefteq P$, so $Q_0\not\sim_c Q_0^g$ and $j_D(c)=2$.
  - Correct.
- **§8.**
  - Each $G_i$ has an elementary CD member outside $N$, by comparing $j$-values. This uses
    $j_{G_1}(z_1)=2$ from $W$ and the exterior member $CS_1$.
  - The $g_i$ preserve classes for multiplicity-one colours $a\ne e,z_i$ (the action lemma in
    $G_i$, with the congruence restricting unchanged).
  - $z_1$ is inactive in $M$:
    - interior members, via the chain $U<S_1<S$;
    - exterior members, via the lift/involution argument giving $s\in S_1$.
  - The active-count comparison then forces $c$ to be inactive in $N$.
  - $N$ and the $g_i$ generate $P$, which contradicts the movement found in §7.
  - Correct.

## 4. What is closed

- O8b: closed (§2).
- O8a case 1 ($c=z_1$): closed (§5).
- O8a case 2 ($c\notin Z$): closed (§§7–8).
- Hence O8a, O8b and `leaf_O8` are all closed. There are no new open sub-branches.

## 5. Minor wording fixes (non-blocking)

- §7: "it centralizes $FS_1$" refers to $b^2$, not $b$. This should be made explicit.
- §5: the absence test needs $d(z_i)=0$, i.e. $h=0$, from the §3 case-1 constraint. It should
  cite §3 explicitly at that point.
- §§4 and 6: "transposition preserves labels" is applied to subintervals. It would help to state
  once that this is the §1 diamond lemma, restricted to the interval.
- Lean formalization will need the H2.9 / L2 Lemma 1–6 inputs as named lemmas, since H2.9 is
  not a separate CONTEXT entry. It was re-derived in the L2 review.

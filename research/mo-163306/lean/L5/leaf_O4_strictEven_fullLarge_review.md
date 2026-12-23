# L5 review — `leaf_O4_strictEven_fullLarge`

**Verdict: ACCEPT as a split only.** The sole claimed closure, Γ, is proved.
Γ_J is a valid reduction, not a second closure. The whole Lean leaf remains
open. Several incidental claims in §§3–5 should not be carried forward; see
the corrections below.

## Mechanical screen

I reran both supplied GAP scripts. All assertions passed, with only the
expected warnings for top-level variables in lambdas. The counts reproduce
the draft exactly:

| Script | Counters | CPU ms |
|---|---|---:|
| `fullLarge_gamma.g` | `[29608, 9200, 7958, 3460]` | 69204 |
| `fullLarge_gammaJ.g` | `[16864, 67448]` | 193156 |

I also checked all nonabelian SmallGroups of order 32, normal $N$ with
$P/N$ Klein, and abelian normal $B$ supplementing $N$. For $r=2,\ldots,5$,
I formed the three factors from $\gamma_r(N)$ and $[B\cap G_v,{}_{r-1}N]$.
Their product agreed with the directly iterated $\gamma_r(P)$ in 7,888
tests (1,008 with nontrivial $\gamma_r(N)$). In all 6,892 cases of equal
factor sizes with one factor equal to $\gamma_r(N)$ the product collapsed
to $\gamma_r(N)$, including 992 nontrivial cases.

An independent binary-module check of J0 used $B=\mathbb F_2^5$ with
$U=\langle e_1,e_2\rangle$, $T=T_0=U+\langle e_3\rangle$. I enumerated two
ordered $L$-generator differences killing $U$, sending $e_3$ into $U$
and $e_4,e_5$ into $T_0$, retaining common kernel $U$. The extra $C$
difference killed $T_0$ and sent $e_4,e_5$ to $e_1,e_2$. For all 55,800
models, adjoining this difference left iterates of lengths 2 and 3 unchanged
on all three exterior representatives. Of 53,280 models of length 3,
30,240 had an exterior vector killed at length 2. These are local action
tests, not witnesses, and no test establishes minimality.

## Hypotheses and citations

`Skeleton.lean` lines 12425–12429 require `Branch 1 1`, `b = 1`, the plane,
`s = 1`, `strictEven`, $2a=e\ge16$, $k\ge4$. `Branch` extends `Safe`,
which supplies minimality and $MN=P$. The index $k$ is a power of two,
so the accepted L4b $k=4$ result leaves exactly $k\ge8$.

* The strict-weight CD setup is the reviewed L2 O4 setup and L3 strictEven
  §§1–3, 7, as restated in L4b §1. In particular $M=DB$, $B=Z(H)$ is
  normal in $P$, and $B/T\simeq P/N$. The index $[D:FL]=ej/(4a)=1$
  gives $D=FL$, $H=FB$, $M=HL$; $j=2$ and $[C:C_0]=2$ give $J=LC$.
  Thus $FJ=DJ$ is the even part of $N$. With $I=U=B\cap C$,
  normality gives $[B,C]\le U$, $[B,L]\le B\cap J=T_0$; $C=Z(J)$
  centralizes $T_0$ and $F\le H$ centralizes $B$. Also $C_B(L)=U$
  since $M=HL$ and $Z(M)=U$. These justify F1–F3.
* F4 holds: $J$ is the CD top of each line, by equal line/kernel mass and
  $b=1$ (also `O4Mixed.line_data`, lines 10439–10450, whose hypotheses
  do not require mixed projection). CD tops and their centres transport
  under isomorphisms. No isomorphism of lines has to preserve $N$.
* The only descent used is CONTEXT r2 Lemma 10, CASETREE F13,
  `descent` / `Escape.common_zero`. The lower-central rule transports by
  induction because isomorphisms transport commutators, not merely because
  its values are characteristic. The r8 Theorems 6 and 18 and c1 H4.2 are
  accepted background, not prerequisites. At $r=2$ Γ rules out a trivial
  action by any nonzero direction on $N^{ab}$; it need not independently
  prove $M'\ne N'$. No do-not-cite item or unreviewed L3 §9 is needed.

## Proof audit

**A0 and A1.** All the factors being distributed over commutators are
normal: the terms of $N$ are characteristic in $N$, the relative iterates
use two normal subgroups, and the module terms are $N$-stable and centralized
by $B_0$. The group-ring identity in A0 gives $\gamma_r(N)-1\subseteq
\Delta_N^r$ by induction (the elements congruent to 1 form a subgroup).
This absorbs the only extra cross-term. For A1, conjugation by $N$
preserves $\Delta_J^s$, so $\Delta_J^s\mathbb Z[N]b_0=
\mathbb Z[N]\Delta_J^s b_0$. In particular a zero iterate on the one lift
is zero on its normal closure. Using inverse conjugations for a left
action does not change any of the generated subgroups.

**Γ and Γ\*.** A0 gives equality on one line. Equal orders and the common
inclusion from $N$ give equality on all three. Each exterior $b$ belongs
to one such line and $T\le N$, so $\Delta_N^{r-1}B\le\gamma_r(N)$.
A0 on $M=DB$ then gives $\gamma_r(M)\le\gamma_r(N)$, hence equality.
The common subgroup is in $D$, nontrivial for $r\le c$, and F13 applies.
The product identity follows for **all** $r\ge1$ by A0 on $P=NB$ and
the cover of $B$ by its three line intersections. This unrestricted range
justifies the class equality even above $c$. The kernels comparison uses
that $D$ and $L$ have identical action on $B$ since $D=FL$.

**J0 and Γ_J.** The length exists by nilpotence of $M$, and
$2\le\ell\le c$. Any word of length at least two with a $C$ difference
vanishes: its image is in $U$ and it kills $T_0\supseteq U$, while $L$
sends $B$ into $T_0$ and fixes $U$. For $s=\ell-1\ge2$ the silent lift
therefore gives equality in A1 with $[N,{}_sJ]$ on one line. F4 and
inclusion propagate this to every line, forcing $\Delta_L^s B\le
[N,{}_sJ]\le\gamma_\ell(N)$ (the interior vectors are already in $N$).
Γ\*(c) gives the asserted common nontrivial kernel term. The length-$\ell$
relative iterate is common on the lines without the silent-lift assumption.
No equality of the two different rule values on the kernels and lines
has been proved. Controlling the odd words would suffice for Γ at
$r=\ell$; it is not a necessary strategy for every possible descent.

**S1–S6.** S1–S5 follow as stated for $2\le r\le c$: in S5, $F$
acts trivially, so differences from $FJ$ alone cannot account for the
escape. For S6 put $A=L/(XC_0)$ and take $A_1\le A$ with preimage
$L_1\le L$. The optimal pair $(HC,T_0)$ and $HC\cap L=XC_0$ give
$|HC||T_0|\ge |HCL_1||C_{T_0}(A_1)|$, proving the CD inequality.
The two index formulas use $[B:U]=4a$, $[B:T]=4$, $[T_0:U]=k$.
Noncyclicity is L3 §7. The reference “(1)” means **both** assumptions
$2B\le U[T_0,M]$ and $T_0=UB^2[B,M]$ of L4b §1. Under them
$S_N=f(T_0)\le C_0$; an odd element in $f(C_0)$ would give
$C^2\le W[S_N,F]\le W[C_0,F]$, hence $C^2\le R[C_0,F]$ by intersection
with $H$. Applying $f$ puts every square of $f(C_0)$ in $D$, impossible
for an odd lift.

## Corrections outside the claimed closure

1. **§3 transfer:** require $M=DB$. This covers strict O4 and
   `O6.planeStrict`, not all plane leaves. In equal weight $K_M\le K_D
   \le D$ (L2 O4, “Equal weight”; L4b O6 plane equal §0), so there is
   no exterior lift in $K_M$.
2. **§§4–5:** L3 (8) proves faithfulness on $T_0$, **not** $T_0/U$.
   In the flat case the quotient action is trivial. Outside the flat case
   noncyclicity and order at least eight do not establish generator rank
   at least three (consider $C_4\times C_2$ as an abstract type). Replace
   this with “not an elementary plane of order four.” The L3 §8 argument
   bounds $[T_0:S]$ by two only in its stated range; failing that proof
   does not establish existence of a configuration with $S_M<T_0$.
3. **§5 flat case:** $\Delta_J^3B=0$ does **not** make Γ_J vacuous.
   In fact $\ell=3$ here: $\ell\le2$ would give $[B,M]\le C_B(L)=U$,
   contrary to L3 §3 since $BD=M$. Γ_J applies precisely when
   $\{b\in B:[b,M]\le U\}$ contains an exterior element. L3 §3 precludes
   that subgroup surjecting onto the plane, not having image a line.
4. **§§1, 6:** the third row of the opening table is nested in S,
   not disjoint from it. The constraints are in §6. The indication
   $|P|\ge2048$ is only the cited weak bound, not a smallest attainable
   order.

## Exact residual

One can test Γ at **$r=c$ alone**. If containment holds at $r<c$, applying
$\Delta_N$ once sends the contained module into
$[\gamma_r(N),N]=\gamma_{r+1}(N)$, and iteration reaches $c$.
Thus the sole residual is $k\ge8$ with
$\Delta_N^{c-1}b\not\subseteq\gamma_c(N)$ for every $b\in B\setminus T$,
equivalently $\gamma_c(G_v)>\gamma_c(N)$ on every line. Within it, the
silent-lift condition of Γ_J and its negation are disjoint open cases.
For $r>\ell$ the kernel equality is automatic as well:
$\gamma_r(M)=\gamma_r(D)\le\gamma_r(N)$ and the orders agree.
None of these kernel equalities closes S.

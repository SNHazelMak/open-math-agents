# Lnd2 — bounded normal-form search for locally non-increasing nondirect covers

## Claim

For a cover $\pi:P\twoheadrightarrow Q$ put
\[
 R(P)=\{\alpha\in\operatorname{Aut}(P):\pi\alpha=\pi\}.
\]
All GAP identifications below are for fixed-quotiont covers, not merely for
isomorphism of the underlying groups.  Define the **local gain**
\[
 g_0(P,\pi)=\log_p|R(P)|-\log_p|\ker\pi|
\]
when both orders are powers of $p$.

The following finite search theorem is proved.  A subgroup $V$ of
$C_{\operatorname{Aut}N}(Z(N))$ is admissible when $V\cong C_p^2$, every
nonidentity element is noninner on $N$, and
$[[N,V],V]=1$.  Let $Q/Z(Q)$ act through an ordered basis of $V$.

1. For every SmallGroups $2$-group $N$ of order at most $16$ there are exactly
   $42$ $C_{\operatorname{Aut}(N)}(Z(N))$-conjugacy classes of admissible $V$.  Including
   all six ordered bases and both
   $Q=D_8=\operatorname{SmallGroup}(8,3)$ and
   $Q=Q_8=\operatorname{SmallGroup}(8,4)$ gives $504$ actions.  Every relative
   automorphism group is a $2$-group, and every gain is at least $4$; none is
   locally non-increasing.
2. For $N=\operatorname{SmallGroup}(16,3)$, there are $16$ such classes.
   Including all ordered bases and the eight class-two bases
   $Q=(8,3),(8,4),(16,3),(16,4),(16,6),(16,11),(16,12),(16,13)$ gives $768$
   actions.  The gain is $4$ for the first five bases and $6$ for the last
   three (each row contains $96$ actions); again there is no non-increasing
   edge.
3. The explicit central-shear families
   \[
   N_m=D_8\times C_{2^m},\qquad m=1,\dots,7,
   \]
   with quotient base $D_8,Q_8$, or $(16,3)$, and
   \[
   M_m=\operatorname{SmallGroup}(27,4)\times C_{3^m},\qquad m=1,\dots,4,
   \]
   with quotient base either nonabelian group of order $27$, satisfy the
   same normal-form hypotheses.  They contain $|N_m|\le2^{10}$ and
   $|M_m|\le3^7$.  Their gains are all positive; the observed minima are
   $4$.

Consequently the minimum gain in the reported $1301$ screen executions is
$4$, and **no screened Lnc-normal-form cover has
$|R(P)|\le|\ker\pi|$**.  This is a bounded, exact finite result, not a claim
about all kernels at these orders or all covers.

There is also a precise near-miss with a second-step obstruction.  Let
$N=\operatorname{SmallGroup}(16,3)$, $Q=D_8$, and let $r,s$ generate $D_8$
with $r^2=s^2=1$ modulo $Z(Q)$.  Let $f_1,\dots,f_4$ be the standard pc
generators of $N$.  The two automorphisms
\[
\begin{aligned}
 x &: f_1\mapsto f_1f_3,\qquad f_2\mapsto f_2f_4,\\
 y &: f_1\mapsto f_1f_3f_4,\qquad f_2\mapsto f_2
\end{aligned}
\]
generate an admissible $C_2^2$.  Set $P=N\rtimes Q$, with $rZ(Q)\mapsto x$
and $sZ(Q)\mapsto y$.  Then $P\cong\operatorname{SmallGroup}(128,1401)$,
$\ker\pi=N$, and
\[
 |R(P)|=2^8=16|\ker\pi|.
\]
Moreover $T_Q(P)$ has order $|Q||R(P)|=2048$, and its relative
automorphism group over $Q$ has order
\[
350490707179057918771200
 =2^{44}3^5 5^2 7^2\,17\,31\,127.
\]
Thus this seed enters a non-$2$-group at its next cover level and cannot
continue an NDL.  In particular it is a certified near-miss, not an example
or a two-cycle.

An explicit pc presentation of $P$ is
\[
\langle F_1,\ldots,F_7\mid
F_1^2=F_5,\ F_2^2=F_3^2=\cdots=F_7^2=1,\ 
[F_2,F_1]=F_5,\ [F_3,F_1]=F_6,\ [F_4,F_1]=F_5F_6,\ 
[F_3,F_2]=F_7,\ [F_4,F_2]=F_5
\rangle
\]
with every unspecified commutator equal to $1$.  The GAP scripts reconstruct
the distinguished kernel and quotient rather than identifying them by the
printed $F_i$ notation.

## Proof

This proof is finite and computer-assisted.  The theoretical parts are
exact; the GAP certificates perform the finite enumerations and the
automorphism calculations.

### 1. Exhaustiveness of the enumerated action data

For each $N$, GAP computes $A=\operatorname{Aut}N$ and the pointwise
stabilizer $C=C_A(Z(N))$.  Every admissible $V$ is a subgroup of $C$.
Conjugacy classes of subgroups of $C$ are enumerated by
`ConjugacyClassesSubgroups`; hence one representative of each isomorphism
type is tested after conjugation by an automorphism fixing $Z(N)$.
Conjugating $V$ inside $\operatorname{Aut}N$ gives a cover isomorphic over
$Q$, so this does not omit a fixed-quotient isomorphism class.

The code retains exactly the classes with
$|V|=p^2$, elementary abelian type, every nonidentity element outside
$\operatorname{Inn}N$, and $[[N,V],V]=1$.  The last assertion is checked
from generator displacements: for $a,b\in V$ and every generator $n$ of
$N$, it verifies
\[
 d_a(n)=n^{-1}a(n),\qquad d_b(d_a(n))=1.
\]
An action from $Q/Z(Q)\cong C_p^2$ onto $V$ is uniquely specified by the
images of an ordered independent pair, so the six ordered bases in the
claim are complete.  Thus the counts in (1) and (2) are exhaustive for the
stated normal-form subclass.

For (3), put $N=D_8\times\langle t\rangle$ (respectively
$\operatorname{SmallGroup}(27,4)\times\langle t\rangle$), and let
$d_1,d_2$ be the two generators of the first factor.  The maps
\[
 a_1:d_1\mapsto d_1t^{t_0},\quad d_2,t\mapsto d_2,t,\qquad
 a_2:d_2\mapsto d_2t^{t_0},\quad d_1,t\mapsto d_1,t
\]
with $t_0=p^{m-1}$ have order $p$, commute, fix the centre, and have all
displacements in the fixed cyclic factor.  Hence they generate an
admissible $C_p^2$ whenever their outer images are independent; the
scripts check bijectivity and the resulting semidirect action.  These are
explicit pc constructions in the requested order range.

### 2. The relative order and the non-increase test

For each semidirect cover, GAP stabilizes $N$ in $\operatorname{Aut}P$ and
then takes the kernel of the induced action on the cosets of $N$.  By
definition this kernel is exactly $R(P)$.  The scripts reject the case
unless `Size(R)` is the appropriate $p$-power.  Their final arithmetic
uses exact GAP integers, not floating-point logarithms.

The resulting counts are:

| check | coverage | covers | gain profile | non-increasing |
|---|---|---:|---|---:|
| order $\le16$ kernels, $Q=D_8,Q_8$ | 42 admissible classes, six bases | 504 | $444$ gain $4$, $60$ gain $5$ | 0 |
| $N=(16,3)$, eight class-two bases | 16 classes, six bases | 768 | $480$ gain $4$, $288$ gain $6$ | 0 |
| binary central shears | $m=1,\dots,7$, three $Q$ | 21 | gain $4,5,6$ | 0 |
| ternary central shears | $m=1,\dots,4$, two $Q$ | 8 | gain $4,5$ | 0 |

This proves parts 1–3 of the claim.

### 3. The two-step near-miss

For the displayed $(N,Q,x,y)$, the class, outer-faithfulness,
double-commutator condition, and $|R|=2^8$ are checked in
`Lnd2_check2.g`; the independent reconstruction in `Lnd2_check4.g`
checks the SmallGroups identity
$P\cong\operatorname{SmallGroup}(128,1401)$.  It then builds
$T_Q(P)$ as the canonical semidirect product $R(P)\rtimes Q$ (the Lnc
section of $T_Q(P)\to Q$).  U2(A1), verified in
`../g19/U2_gen.md`, gives
\[
 \lvert T_Q(P)\rvert=|Q|\,|R(P)|=8\cdot256=2048.
\]
The exact relative-automorphism kernel computation gives the displayed
factorization.  Since it has an odd factor, $T_Q(P)$ is not an allowable
next member of an NDL, which is required to be a $2$-group at every level.
Thus the near-miss cannot lie on the requested periodic orbit.

## Computational checks

All scripts call `ScreenSelfTest()` from the trusted `../screenlib.g`,
use
`Image(IsomorphismPcGroup(AutomorphismGroup(G)))`-style genuine
automorphism groups, and were run with GAP 4.16.1 and a 900-second kill
timeout.

* `Lnd2_check1.g` / `Lnd2_check1.out`: exhaustive order-$8$ and order-$16$
  kernel screen; final line `Lnd2 CHECK1 PASS`.
* `Lnd2_check2.g` / `Lnd2_check2.out`: every admissible action of the best
  kernel against all requested order-$8$ and class-two order-$16$ bases;
  final line `Lnd2 CHECK2 PASS`.
* `Lnd2_check3.g` / `Lnd2_check3.out`: central-shear families through
  $2^{10}$ and $3^7$; final line `Lnd2 CHECK3 PASS`.
* `Lnd2_check4.g` / `Lnd2_check4.out`: exact two-level trajectory of
  $\operatorname{SmallGroup}(128,1401)$; final line
  `Lnd2 CHECK4 PASS`.

## Relevance

The necessary local condition $|R(P)|\le|\ker\pi|$ from U2 and the
telescoping order formula $|T_Q(P)|=|Q||R(P)|$ now has a reproducible
starting sieve.  The natural class-two, centre-killing, outer-faithful
families searched here are uniformly four or more $p$-powers away from the
required edge.  The exact near-miss is especially useful as a negative
control for later generators: a method that reaches it must continue one
more level, where the odd automorphism factors immediately make the
candidate ineligible.  The next constructive search should therefore
target actions and kernels beyond this normal-form subclass (larger
outer-action kernels, nonsplit cyclic-centre inputs, or kernels larger than
$16$ with genuinely different relative-automorphism patterns), rather
than repeating these action classes.  No MO 27861 counterexample is claimed.

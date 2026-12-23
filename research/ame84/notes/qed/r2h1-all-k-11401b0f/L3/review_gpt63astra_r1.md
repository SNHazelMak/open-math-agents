# Review of `L3/proof_gpt63astra_r1.md` (round 1)

**Verdict: gap.** The document does not prove L3 and says so itself
("Status: partial, not a proof of L3"; §8 "L3 and the unrestricted H1
remain undecided"). It gives no counterexample (no label assignment), so
L3 is neither proved nor refuted. Every intermediate claim I checked is
correct. Proofs are complete for the restricted families stated, apart
from the cited computer-assisted exact classification. Nothing found is
**wrong**.

## What L3 asks and what is delivered

L3: for $C=Q^8$ ($k=256$, $M=2^{65512}$) **no** labels $z$ satisfy the
L2 histogram test on all 35 cuts. This is equivalent to the
nonexistence of a flat, dyadic-phase AME(8,4) state $\sum_x\zeta^{z_x}|x\rangle$.
That question is open, so an unconditional proof would be a new result.
The document excludes restricted families only:

* §2: labels that agree on words with ≤2 exceptional symbols with a
  ternary-pairwise model whose ordinary rectangles are signs. A robust
  form gives ≥56 local / ≥83 global discrepancies.
* §3: pairwise labels with disjoint 2-adic valuation sets.
* §4: a graph sign times phases on disjoint ≤3-bit blocks, or any family
  whose active masks are independent.
* §5: all global pairwise sign models; a graph sign times affine-subspace
  sign switches of codimension ≥3 with independent stacked constraints;
  a graph sign times sign functions of independent blocks of ≤4 linear
  forms.
* §6: necessary conditions on cubic bit signs: an exact criterion,
  rank bounds 10/12/12/14, and a required inconsistency of a binary
  linear system.
* §7: a necessary low-bit condition for arbitrary labels: the row
  differences of $z\bmod2$ span a self-orthogonal space at every cut,
  and the stated degree restriction follows.

None of these covers arbitrary labels. The gap is the whole general case.

## Step-by-step check

**§1 setup.** $|C|=256k$ forces $C=Q^8$. With $N=65536$, L2 gives
$M=2^{N-24}=2^{65512}$. The 25-label gauge is correct: the subtracted
term vanishes on word $0$ and on each $x_ie_i$.

**Graph obstruction.** If every balanced crossing block is invertible,
then no nonidentity element $X^uZ^{\Gamma u}$ is supported on ≤4 sites.
Put those sites in $A$; then $\Gamma_{BA}u_A=0$, so $u=0$. That gives a
stabiliser $[[8,0,\ge5]]_4$ code, with qubit pairs as sites. I checked
the citation in the downloaded arXiv HTML (v2):

* Theorem 21 and Corollaries 23–24 give a bijection between stabiliser
  codes over $\mathbb F_{2^h}$ (additive, i.e. $\mathbb F_2$-linear,
  trace-symplectic self-orthogonal codes) and binary stabiliser codes on
  $hn$ qubits. Site weight is preserved.
* §5.2 rules out $[[7,1,4]]_4$ by a Sage/GAP computation.
* Lemma 49 (projection) then rules out $[[8,0,5]]_4$.

The remark that the code need not be $\mathbb F_4$-linear is therefore
justified. The label **computer-assisted exact (external)** is
appropriate. The "≤5 sites" sentence is superfluous but harmless.

As numerical sanity only, a local search over symmetric 16×16 graphs
never got below 9 singular crossing blocks ([9] in `verify_part2.out`).

**§2.**

* Normalization: subtracting the table's zeroth row and column leaves
  ordinary entries equal to base-$(0,0)$ rectangles, which lie in
  $\{0,H\}$. That gives $Hp^T\Gamma p$ with an arbitrary binary
  $2\times2$ matrix $\Gamma_{ij}$.
* $\ker\Gamma_{BA}=0$ forces every per-site component $(\Gamma_{BA}d)_j$
  to vanish. So the constant $s$ is exact on ordinary columns, and each
  exceptional column site adds a fixed residue $t_j$.
* Column counts are $81+4\cdot27+6\cdot9+13=256$.
* The closed form $3+2p(3-r)$ checks for all $(p,r,q)$.
* Exhaustive check: the minimum of the known part over all
  $t\in(\mathbb Z/16)^4$ and $(\mathbb Z/32)^4$ is exactly 27
  ([1], **computer-assisted exact**).
* Robust count: the per-site matching realizing $d$ is a perfect matching
  between the rows. There are $2^{d_0-1}3^{4-d_0}$ disjoint unordered
  pairs, minimum 8, so ≥56 discrepancies.
* Global count: $P(\le2\text{ exc})=44469/65536$ and
  $\lceil 56/P\rceil=83$ ([2]).

**§3.**

* Rounding lemma: the component-parity argument is valid. Boundary
  entries are known, and isolated vertices are covered by their own
  row/column equation. Every normalized $3\times3$ table mod 8 and mod 16
  has a faithful $G$ ([3], exhaustive).
* Theorem: the row phase ratio factorizes over the $B$ sites. A
  vanishing four-term sum of $2$-power roots of unity pairs into
  antipodes (L2 minimal polynomial), so one pair is ordinary.
* Valuations: a residue outside $\{0,H\}$ has valuation $<v_2(H)$.
  Disjoint valuation sets give a unique minimum, so the sum is not $H$.
  Otherwise the faithful bits sum to $(\Gamma_{BA}d)_j\cdot w=0$.
  The argument is correct.

**§4.**

* The identity $1+D_A=\frac1{256}\sum_{u,v}\mathbb E_x(\cdots)$ follows
  from the substitution $a'=a+u$, $b'=b+v$. It is confirmed numerically
  on a 4-site analog (error $10^{-15}$).
* The Walsh-product formula for the rectangle mean is confirmed
  numerically ([4]). Also, $\exp(4i\theta\chi)=c+ib\chi$, and surviving
  $J$ have even size.
* Empty-subset term: this is the exact mean over independent
  $\xi_s$-flips $ss^T$. The diagonal is irrelevant because $u,v$ are
  disjoint. The graph obstruction then gives ≥36 against 35.
* The deduced "even circuit of length ≥4" is correct.
* Block example: within a block, $u,v$ are disjoint and nonzero. The
  solution set of $s\cdot u=s\cdot v=1$ has ≤2 elements, and they are
  independent. Blocks are disjoint, so there are no circuits.
* Unary site phases do not change $|\langle\text{row},\text{row}'\rangle|$.

**§5.**

* Mean identity: the rectangle sign depends only on per-site zero flags
  and unordered letter pairs. Under a uniform exceptional symbol, the
  projected uniform nonzero bit pair gives a uniform unordered pair
  among 6. **Computer-assisted exact** check on a random global pairwise
  sign model: $1+D_A=\mathbb E_\Gamma|\ker\Gamma_{BA}|$ on all 35 cuts,
  averaging over all $4^8$ exceptional choices ([5], Fractions).
* Affine reflections:
  * The plane count $4/2^h$ is correct.
  * The mixture "zero w.p. $1-8/2^h$, else uniform alternating" has mean
    0 on independent pairs (a nonzero linear functional of the entries)
    and 1 on dependent ones.
  * $L^TRL$ is symmetric with zero diagonal.
  * Exact check with $h=3,4$ and stacked rank 7, using the full $R$
    distribution: equality on all 35 cuts for two random instances
    ([6]).
* Consequence: the removal of quartic and cubic terms by products of
  affine forms is correct. The degree-3 part of
  $(y_1+ay_4)(y_2+by_4)(y_3+cy_4)$ is as stated. The products are
  indicators of codimension-3 or -4 affine subspaces, and independence
  is inherited.

**§6.**

* $\Delta_u\Delta_vF=T(u,v,x)+c(u,v)$ holds, and $c(u,\cdot)$ is linear
  on $R_u$ by the telescoping shown.
* Exact check on a random cubic: $S_u\in\{0,|R_u\cap\mathbb F_2^B|\}$
  and $1+D_A=\frac1{256}\sum_uS_u$ on 4 cuts ([7]).
* $\dim W\ge5-r$: pivot coordinates lie off $u$'s sites, and the
  placement uses ≤4 sites. This gives radical dimension $\ge6-r$ and
  hence ranks 10/12/12/14.
* Inconsistency criterion: $T(\cdot,\cdot,x)$ is a symmetric
  zero-diagonal matrix, so the random graph reproduces every rectangle
  mean. The criterion is correct, and so is the ≤113-row certificate
  form.

**§7.**

* Dividing by the common $2$-power is legitimate because a not-all-zero
  label set has $e\le\log_2M-1$, so $H$ stays in the subgroup.
* $v_\eta(256)=8\cdot2^{m-1}\ge3$ for $m\ge2$, and for $m=1$ we get
  $256/4=64\in(2)$.
* The reduction modulo $\eta$ is correct. Conjugation is trivial in
  $\mathbb F_2$.
* The monomial argument is correct: summing over $B$ keeps exactly the
  monomials containing all 8 $B$-bits, and squarefree representation is
  unique.
* Test on orthogonal 256×256 dyadic matrices: DFT$_{16}\otimes$DFT$_{16}$
  with random row/column phases and permutations, mod 16 and mod 32.
  All row- and column-difference spans are self-orthogonal. A
  random-label control fails, as expected ([8]).

## Hidden hypotheses / scope

* The restricted theorems state their hypotheses explicitly; I found no
  hidden ones.
* Only the graph obstruction rests on external computation (BMS), and it
  is cited and labelled correctly.
* §8 correctly notes that full support does not force any of these
  ansätze.
* The file `L3/lp_flat.py` in this directory is **not cited** by the
  proof ("no new computation"). It has no output file and plays no role
  in any claim. I did not treat it as part of this submission.

## Required to close L3

The general case remains: arbitrary $z:Q^8\to\mathbb Z/2^{65512}$. This
is exactly the open question of flat dyadic AME(8,4) states. Either a
general argument is needed, for example bounding the negative
interference term of §4 for all Walsh spectra, or an explicit witness.

## Replay

Scripts and outputs are in `L3/verify_gpt63astra_r1/`:

* `verify_part1.py` → `verify_part1.out`, checks [1]–[5]
* `verify_part2.py` → `verify_part2.out`, checks [6]–[9]
* `bms_v2.html` / `bms_v2.txt`: the downloaded arXiv HTML used for the
  citation check

Exact checks use integer or `Fraction` arithmetic. [4] and [9] are
**numerical** sanity checks only.

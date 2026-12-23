# L3, round 1 — open; exact obstructions at full support

**Status: partial, not a proof of L3.** There is no counterexample here.
I exclude several families of simultaneous labels, notably *all arbitrary
two-site sign tables*, not just quadratic bit phases. I also give a
necessary interference condition for arbitrary labels. The negative
results use a published **computer-assisted exact** stabiliser
classification; the reductions and identities below are **proved**.
There is no new computation and no numerical evidence.

## 1. Setup and external input

At $k=256$ the set is all of $Q^8$, $Q=\{0,1,2,3\}$, by cardinality in
[H1](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean)
([API](https://lefttosolve.com/api/problems/OpenQuantumProblem35.ame_8_4_open),
step `OpenQuantumProblem35.ame_8_4_open.R2.H1`). Use
[L2](../plan.md) with $M=2^{65512}$, $H=M/2$, and
$f(x)=\exp(2\pi i z_x/M)$. For any oriented cut $A|B$ and distinct
rows $a,a'$, the differences $z_{ab}-z_{a'b}$ have equal counts in
every pair of bins $s,s+H$. In particular the rows of $f$ are
orthogonal. Subtracting $z_0+\sum_i(z_{x_i e_i}-z_0)$, where $x_i e_i$
denotes the word supported at most at $i$ with letter $x_i$, normalizes
the 25 indicated labels to zero and only translates these histograms.
I allow arbitrary one-site terms throughout.

**Binary graph obstruction (computer-assisted exact input).** Let
$\Gamma$ be any symmetric $16\times16$ binary matrix with two bits per
site. Then some balanced crossing block $\Gamma_{AB}$ is singular.
Indeed, delete the irrelevant diagonal and consider the binary graph
state with signs $(-1)^{\sum_{p<q}\Gamma_{pq}x_p x_q}$. It is stabilized
by the 16 commuting Pauli generators $X_p Z^{\Gamma e_p}$, independent by
their $X$ parts. A product indexed by $u$ has site support the union of
the supports of $u$ and $\Gamma u$. If all blocks were invertible, no
nonidentity product could be supported on at most four sites: include
those sites in $A$, so $\Gamma_{BA}u_A=0$. There is a product supported
on at most five sites by taking $u$ on a chosen five-set in the kernel
of its $6\times10$ crossing block. Thus the paired stabiliser would be
an $[[8,0,5]]_4$ stabiliser. This contradicts S. Ball, E. Moreno and
R. Simoens, *Stabiliser codes over fields of even order*,
[arXiv:2401.06618v2](https://arxiv.org/html/2401.06618v2),
§3.1 (binary correspondence, Theorem 21 and Corollaries 23–24),
§5.2 (classification
excluding $[[7,1,4]]_4$ and projection by Lemma 49). The code need not
be linear over the quaternary field.

## 2. Ternary restrictions of pairwise tables

**Theorem (proved using the graph obstruction).** Choose one exceptional
symbol $*_i$ at each site; call the other three ordinary. Suppose that
on the words with **at most two exceptional symbols**

$$
z_x=c+\sum_i u_i(x_i)+\sum_{i<j} V_{ij}(x_i,x_j)\pmod M .
$$

Assume that on each ordinary-by-ordinary $3\times3$ table all additive
rectangle differences of $V_{ij}$ belong to $\{0,H\}$. There are **no**
restrictions on the other entries of the tables, or on labels of words
with three or more exceptional symbols. Then L2 fails. In particular
this excludes arbitrary pairwise sign interactions, including
nonquadratic functions of the 16 bits.

**Proof.** Name the ordinary symbols $0,1,2$ independently at each site.
Subtract row and column terms of each table so its zeroth row and column
vanish, absorbing those terms in $u_i,c$. On ordinary symbols the
remaining table is exactly

$$
H\,p(x_i)^T\Gamma_{ij}p(x_j),\qquad
p(0)=0,\quad p(1)=(1,0)^T,\quad p(2)=(0,1)^T
$$

for a binary $2\times2$ matrix, with the bit product evaluated modulo
two. Assemble the symmetric graph by transposing the reverse blocks and
setting the diagonal blocks to zero. Choose a bad cut and
$0\ne d\in\ker\Gamma_{BA}$. Each $d_i$ is a difference of two ordinary
points, including $(1,1)^T=p(1)-p(2)$. Realize $d$ by distinct ordinary
rows $a,a'$. On ordinary columns the row difference is a constant $s$:
the crossing contribution is $H d^T\Gamma_{AB}p(b)=0$. On columns with
exceptional set $J\subset B$, $|J|\le2$, the difference has the form

$$
s+\sum_{j\in J}t_j ,
$$

since all column-only terms cancel, and each exceptional column letter
changes just its own crossing contribution. In particular the $t_j$
are arbitrary residues, not assumed to be signs.

Put $\epsilon(t)={\bf1}_{t=0}-{\bf1}_{t=H}$ on $\mathbb Z/M$. In the
two bins $s,s+H$, the known part of the count difference is

$$
81+27\sum_{j\in B}\epsilon(t_j)
  +9\sum_{\{j,l\}\subset B}\epsilon(t_j+t_l).
$$

This is at least 27. To see it, let $r$ residues be $H$, $p$ be zero,
and $q=4-r-p$ be neither. After dividing by nine the expression is
at least

$$
9+3(p-r)+\binom r2+\binom p2-rp-\binom q2
=3+2p(3-r)\ \ge 3,
$$

where a mixed pair involving just one of the $q$ contributes zero,
and $p>0$ implies $r\le3$.
Only $4\cdot3+1=13$ columns remain; each can decrease the difference
by at most one. Thus the required equality is impossible. $\square$

**Robust version (proved).** For any fixed choice of exceptions and
model as above, L2 forces at least 56 word discrepancies from the model
among words with at most two exceptions. Indeed for the same nonzero
kernel vector of site weight $d_0$, there are
$2^{d_0-1}3^{4-d_0}\ge8$ disjoint unordered row pairs: at a nonzero
site use either ordering of the unique realizing pair, and at a zero
site any equal ordinary letters. Each row has only one partner for
that vector. For each pair, changing one word changes the bin difference
by at most two, so at least $(27-13)/2=7$ discrepancies are required.
If the model is a fixed global pairwise sign model plus unary phases,
average over independent uniformly chosen exceptional symbols. A given
word has at most two exceptions with probability
$(3^8+8\cdot3^7+28\cdot3^6)/4^8=44469/65536$. Hence at least
$\lceil56\cdot65536/44469\rceil=83$ words must disagree globally.

## 3. A second exclusion for genuinely dyadic pairwise tables

**Theorem (proved using the graph obstruction).** Now assume the
pairwise formula on **all** words, with no sign assumption. Fix ordinary
triples as before. For a vertex $j$ and a pair of its ordinary letters,
consider for each $i\ne j$ the three rectangle differences on edge
$ij$ obtained by choosing a pair of ordinary letters at $i$. Record the
set of 2-adic valuations of these differences **outside** $\{0,H\}$
(valuation of a nonzero residue means that of any representative).
If for each $j$ and fixed pair the seven sets are pairwise disjoint,
L2 fails. This allows non-sign rectangles on every edge.

**Rounding lemma (proved).** On a $3\times3$ table of residues, there
is a binary $2\times2$ matrix $G$ for which
$(p(a)-p(a'))^TG(p(b)-p(b'))$ agrees with the bit $0$ or $1$ of every
rectangle difference equal to $0$ or $H$, respectively.

Orient the three letter pairs cyclically on each side. The nine
rectangle differences form an array with row and column sums zero
modulo $M$, by telescoping. On the bipartite graph of three row-pairs
and three column-pairs, leave an edge unknown precisely for entries
outside $\{0,H\}$. Prescribe the other bits as stated. In each connected
component of the unknown-edge graph, including isolated vertices,
sum the original row equations and subtract the column equations at
its vertices. The internal entries cancel; the boundary entries are
prescribed, so an even number of their bits are one. Thus the prescribed
incidences demand an even total parity correction in each component.
Assign unknown bits to give every vertex even parity by setting
non-tree edges to zero and eliminating leaves of a spanning tree;
the last equation follows from even total demand. The completed array
has all row and column sums zero over $\mathbb F_2$. The three cyclic
differences of $p$ are the three nonzero vectors, any two independent
and the third their sum. Consequently the array is the table of a
bilinear form $G$: determine it on the first two vectors on each side,
then use the sum relations. This proves the lemma.

**Proof of the theorem.** Apply the rounding lemma edgewise, taking
transposes in reverse, and use a singular crossing block and its two
ordinary rows as in §2. The row phase ratio on all columns factorizes
as a constant times the product of four one-site phase ratios. If the
row inner product were zero, some one-site factor would have sum zero
over its four letters. By the dyadic minimal-polynomial argument in L2,
the four values pair into antipodes; one pair must lie among the three
ordinary letters. For that pair at $j$ the sum of the contributing edge
rectangles must be $H$. If any summand is outside $\{0,H\}$ then the
least valuation is unique by disjointness and is below $v_2(H)$, so the
sum cannot be $H$. Otherwise all summands were rounded faithfully and
their bits sum to zero by $\Gamma_{BA}d=0$, again impossible. $\square$

## 4. A simultaneous identity and interference test for general labels

**Proved.** Identify $Q^8$ with $\mathbb F_2^{16}$ by grouping bits
in pairs. For each of the 35 cuts put

$$
D_A(f)=\frac1{256}\sum_{a\ne a'}
\left|\frac1{256}\sum_b f(a,b)\overline{f(a',b)}\right|^2.
$$

Write $u,v$ for binary vectors supported in $A,B$ respectively,
extended by zero. Expanding the square and writing the second row and
column as translates of the first gives

$$
1+D_A(f)=\frac1{256}\sum_{u,v}\mathbb E_x
 f(x)\overline{f(x+u)f(x+v)} f(x+u+v).
$$

The added 1 is the diagonal. For $f$ a binary graph sign the
expectation is $(-1)^{u^T\Gamma v}$, so summing over $v$ first gives
$1+D_A=|\ker\Gamma_{BA}|$. In particular the sum of the $D_A$ over
all 35 cuts is at least 1 for every binary graph.

For an arbitrary label assignment take any real arguments of $f$ and
expand them in the real Walsh basis:

$$
f(x)=\exp\left(i\sum_s \theta_s\,(-1)^{s\cdot x}\right).
$$

Such an expansion exists by orthogonality of the characters. One can
first remove any binary graph sign, with matrix $\Gamma_0$, before
expanding; include its rectangle sign in the following formulas.
For each $u,v$ let $T=\{s:s\cdot u=s\cdot v=1\}$ and set
$c_s=\cos(4\theta_s)$, $b_s=\sin(4\theta_s)$. The expectation above is

$$
(-1)^{u^T\Gamma_0 v}
\sum_{\substack{J\subseteq T\\ \sum_{s\in J}s=0}}
i^{|J|}\prod_{s\in J} b_s \prod_{s\in T\setminus J} c_s .
$$

Here the sign **multiplies** the sum. Indeed each active character
appears in the argument with multiplier four, others with zero;
expand the exponential as a product and average the characters.
All surviving $J$ have even size by pairing with $u$.

The empty-subset contribution simultaneously on **all cuts** equals
the mean rectangle sign of a random binary graph: take independent
bits $\xi_s$ with $\Pr(\xi_s=1)=(1-c_s)/2$ and use
$\Gamma=\Gamma_0+\sum_s \xi_s ss^T$ over $\mathbb F_2$.
The diagonal is immaterial for disjoint $u,v$. Thus its total
contribution to $\sum_A(1+D_A)$ is at least 36. If L2 holds the
actual total is 35. Consequently the nonempty-subset contributions,
including their signs, summed over the 35 cuts and all $u,v$ **before**
division by 256, must sum to at most $-256$. In particular some active
set of masks with $b_s\ne0$ contains a binary circuit, necessarily
of even length at least four. This is necessary for **every** choice
of graph removed and arguments used. It does not assume that all the
phases are real.

**Example exclusion (proved using the graph obstruction).** A graph
sign times arbitrary unit phases on disjoint blocks of at most three
bits cannot work, even with additional unary site phases. Remove the
unary phases first. Choose arguments blockwise, so nonconstant masks
are confined to individual blocks. Within a block the simultaneous
equations $s\cdot u=s\cdot v=1$ either have no solution or have rank
two, since the restricted $u,v$ are nonzero and disjoint when there is
a solution. There are at most two active masks there, necessarily
linearly independent if two. Different blocks have disjoint supports,
so no circuit exists. More generally the same argument works whenever
each active family is independent, without a block hypothesis.

## 5. Two further applications of the simultaneous identity

**Exact mean identity for pairwise signs (proved).** For a global
pairwise sign model as in §2, choose the exceptional symbols independently
and uniformly, forming the projected graph $\Gamma$ of §2. Then

$$
1+D_A(f)=\mathbb E_\Gamma|\ker\Gamma_{BA}|
$$

for every cut, with the **same** distribution of graphs. In particular
$\sum_A D_A(f)\ge1$ using the graph obstruction. To prove the identity,
in the sum over $u,v$ in §4 take both uniformly random, compensating by
the factor 256. At each site the displacement is zero with probability
$1/4$, else its unordered pair of letters is uniform among six, since
the starting letter and translated letter are independent uniform.
These choices are independent across sites. The rectangle sign depends
only on these zero flags and unordered pairs: each crossing edge
contributes the sign of its two-site rectangle, unaffected by reversing
either pair. In the projected graph the same distribution results:
a uniform nonzero bit pair picks a uniform unordered pair from the
ordinary triple, and averaging over the omitted symbol makes it uniform
among six. Each edge then contributes exactly its original sign on the
selected pair of pairs. Averaging the graph identity proves the claim.

**Affine subspace reflections (proved using the graph obstruction).**
Start with a graph sign and multiply by

$$
\prod_j (-1)^{{\bf1}_{L_j x=a_j}},
$$

where $L_j$ is a binary $h_j\times16$ matrix, $h_j\ge3$, and the
vertically stacked matrix has full row rank. These are arbitrary
affine subspace sign switches subject to the independence condition;
the bits need not be grouped sitewise in the constraints. Then again
$\sum_A D_A(f)\ge1$.

For fixed $u,v$, $L_j x$ are independent uniform vectors. If
$L_j u,L_j v$ are dependent the four translated arguments occur in
pairs, giving rectangle sign one. Otherwise exactly four of the
$2^{h_j}$ base values give a negative rectangle, so the mean is
$1-8/2^{h_j}$. This is the same as the mean sign
$(-1)^{(L_j u)^T R_j (L_j v)}$ when $R_j$ is zero with probability
$1-8/2^{h_j}$ and otherwise a uniformly random alternating matrix.
Indeed its bilinear evaluation vanishes on dependent vectors and is
a nonzero linear functional of the upper-triangular entries for
independent vectors, since some two-by-two minor is nonzero. Take
these matrices independently for different $j$. The simultaneous
rectangle means are exactly those of the graph with the added matrix
$\sum_j L_j^T R_j L_j$. Apply §4. Constraints of codimension one
or two, if present, just contribute signs of bit polynomials of
degree at most two, absorbed into the graph and unary terms.

**Consequence (proved).** A graph sign times arbitrary sign functions
of independent blocks of at most four binary linear forms is excluded.
Here independence means that the concatenated list of forms is linearly
independent, not that the forms involve disjoint sites. To see this,
write each block exponent as a squarefree polynomial over $\mathbb F_2$
(the monomials form a basis by evaluation on subset indicators in
increasing order of size). A quartic term in four variables can be
removed along with all cubic terms by subtracting
$\prod_{i=1}^4(x_i+c_i)$, taking $c_i$ to be the coefficient of the
cubic missing $i$. If there is no quartic but a cubic is present,
rename the variables so $x_1x_2x_3$ occurs. Its full cubic part is
the degree-three part of
$(x_1+a x_4)(x_2+b x_4)(x_3+c x_4)$, choosing $a,b,c$ to give the
other three coefficients (omit $x_4$ on a three-bit block). Each
product is an affine subspace indicator with independent constraints;
the residual has degree at most two. Substitution of the original
linear forms preserves the required independence across blocks.

## 6. A rank and consistency test for cubic bit signs

**Proved.** Let $f=(-1)^F$ with $\deg F\le3$ in the 16 bits. Write
$\Delta_u F(x)=F(x+u)+F(x)$ over $\mathbb F_2$. Then

$$
\Delta_u\Delta_v F(x)=T(u,v,x)+c(u,v),\qquad
c(u,v)=\Delta_u\Delta_v F(0),
$$

where $T$ is the alternating trilinear form obtained by taking three
differences. Indeed the third difference of a cubic monomial is the
determinant on its three positions by expansion, and lower-degree
terms have zero third difference. Let $R_u$ be the kernel of
$v\mapsto T(u,v,\cdot)$. The restriction of $c(u,\cdot)$ to $R_u$
is linear: there $\Delta_v$ acts on $\Delta_u F$ by adding a constant,
and successive translations add these constants.

For any cut and $0\ne u$ on $A$, averaging the rectangle sign over
$x$ kills exactly the terms with $v\notin R_u$. The remaining sum
over $v$ on $B$ is either zero or $|R_u\cap\mathbb F_2^B|$, where
$\mathbb F_2^B$ denotes the eight-bit coordinate space. Thus by §4
orthogonality is **equivalent** to the following condition at all cuts:
for each such $u$ there exists $v$ on $B$ with
$T(u,v,\cdot)=0$ and $c(u,v)=1$. Indeed $u=0$ already contributes the
entire diagonal and every other summand after the $v$-sum is nonnegative.

If $u$ has site weight $r\in\{1,2,3,4\}$, let $W$ be the subspace of
$R_u$ vanishing on the sites of $u$. We must have $\dim W\ge5-r$.
Otherwise at most $4-r$ individual bit coordinates suffice to distinguish
all vectors of $W$ (take pivot columns of a basis). Put their sites
and those of $u$ in $A$, filling to four sites. Now no nonzero $v$ of
$W$ can be supported on $B$, a contradiction. Since $u\in R_u$ but
$u\notin W$, the alternating form $T(u,\cdot,\cdot)$ has rank at most
$16-(6-r)$, rounded down to an even number, i.e. respectively
$10,12,12,14$. Evenness follows by splitting off a nonsingular
two-dimensional alternating plane and its orthogonal complement
whenever the form is nonzero.

**Additional necessary inconsistency (proved using the graph
obstruction).** On the pairs $u,v$ supported on opposite sides of
any balanced cut and satisfying $T(u,v,\cdot)=0$, the binary system

$$
u^T G v=c(u,v)
$$

in the 112 cross-site entries of a symmetric binary graph $G$ must be
inconsistent. Otherwise the graph with matrix $G+T(\cdot,\cdot,x)$
for uniform $x$ has the same mean rectangle signs on every cut: on
the specified pairs by the system, and elsewhere because a nonzero
linear functional of $x$ is balanced. Its mean total defect is at
least one by §4. Equivalently, an admissible cubic would require
a list of at most 113 specified pairs whose left coefficient vectors
sum to zero but whose $c$ values sum to one. This follows by choosing
a basis of the augmented equation rows and expressing $(0,1)$ in it.
The quadratic part of $F$ contributes just a fixed choice of graph
entries, so it cannot repair or create this inconsistency.

## 7. A necessary low-bit condition without a phase ansatz

**Proved.** After the initial gauge normalization, if the labels are
not all zero divide out the largest common power of two and decrease
the modulus accordingly, writing the new modulus as $2^m$, $m\ge1$.
This preserves the histogram test because the occurring residues
and their antipodes belong to that subgroup. Put $P(x)=z_x\bmod 2$
for the reduced labels. At every cut the binary span of the row
differences of $P$ is self-orthogonal, hence has dimension at most
128; the same holds for columns.

In fact put $\zeta=\exp(2\pi i/2^m)$ and $\eta=\zeta-1$. The ring
$\mathbb Z[\zeta]/(\eta)$ is $\mathbb F_2$, by evaluating
$X^{2^{m-1}}+1$ at 1. Each row difference of the phase matrix is
entrywise divisible by $\eta$, and reducing the quotient modulo
$\eta$ gives the row difference of $P$ by the geometric series
formula. The complex inner product of any two such phase differences
is an integer multiple of 256 by orthogonality. After division by
$\eta\bar\eta=-\zeta^{-1}\eta^2$ it still vanishes modulo $\eta$,
since $2\in(\eta)$ and $256=2^8$. Conjugation acts trivially in the
quotient, yielding the asserted binary dot products. The dimension
bound follows from nondegeneracy of the ambient dot product.

In particular all row differences have even weight. In the unique
squarefree binary polynomial for $P$ in the 16 bits, summing over
the eight bits of $B$ retains exactly those monomials containing all
eight, deleting those factors. The result is independent of the
row. Thus a monomial containing both bits at four sites must have
degree exactly eight. All other monomials use both bits on
at most three sites and have degree at most $2\cdot3+5=11$. This
low-bit restriction alone need not control the higher bits.

## 8. Scope

The degree-two support arguments in the [accepted theorem](../../../aletheia/a212cd40-b55d-46fd-b0db-b5fc386a23cc/review_1.md)
use forced squares and do not justify any of the interaction restrictions
above. Full support alone does not force a ternary pairwise table, distinct
valuations, or absence of interfering circuits. I do not have a bound
excluding the required negative interference in general. L3 and the
unrestricted H1 remain undecided by this work.

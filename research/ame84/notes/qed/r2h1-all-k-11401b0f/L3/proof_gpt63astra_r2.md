# L3, round 2 — partial results; L3 is open

**No proof of unrestricted L3 and no counterexample.** This round excludes a
binary graph sign multiplied by an **arbitrary three-site sign function**,
even when that function is not pairwise or cubic. The proof needs the
simultaneous cuts, the order-1,024 coset theorem, and a new exact finite
check on six, not sixteen, bits. I also give a restriction for arbitrary
three-site **complex** phases, and a necessary condition for completely
general phases involving a system of binary equations on Walsh circuits.
These are not hypotheses of L3. There is no numerical inference here.

## 1. Setup and two inputs

As in [L2](../plan.md), at $k=256$ in the
[API](https://lefttosolve.com/api/problems/OpenQuantumProblem35.ame_8_4_open)
step `OpenQuantumProblem35.ame_8_4_open.R2.H1`
([Lean](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean)),
the support is all $4^8$ words. Put $M=2^{65512}$ and
$f(x)=\exp(2\pi i z_x/M)$. A pass implies that $2^{-8}f$ is AME:
on every balanced cut the 256 rows have squared norm 256 before
normalization and are mutually orthogonal by antipodal pairing. These
properties are invariant under multiplication by one-site phases, which
can in particular set $f(0)$ and the 24 distance-one values to 1.

Write the sites as binary pairs. For a symmetric zero-diagonal binary
matrix $G$ put $q_G(x)=\sum_{p<q}G_{pq}x_px_q$, and call $(-1)^{q_G}$
a graph sign. The two inputs below are **computer-assisted exact
(previous work)**:

1. Some $8\times8$ crossing block $G_{BA}$ on a balanced site cut
   $A|B$ is singular. Otherwise the commuting Pauli products with
   binary labels $(u,Gu)$ give a stabiliser on 16 qubits with no
   nonidentity element on at most four paired sites: such a support
   inside $A$ would force $G_{BA}u_A=0$. A nonidentity product on at
   most five sites exists by taking a nonzero kernel vector of the
   $6\times10$ block from five sites to the other three. This
   contradicts S. Ball, E. Moreno and R. Simoens, *Stabiliser codes
   over fields of even order*, [arXiv:2401.06618v2](https://arxiv.org/html/2401.06618v2),
   Theorem 21 and Corollaries 23–24 (grouped binary correspondence),
   §5.2 (exclusion of $[[7,1,4]]_4$ and Lemma 49 projecting
   $[[8,0,5]]_4$). This is not restricted to field-linear codes.
2. In any local bases no AME(8,4) state has support contained in an
   affine binary subspace of dimension 10, with two bits per site.
   This is the elementary-abelian case of the [order-1,024 coset
   theorem](../../../aletheia/ed2a015d-fec5-448b-83c5-8207eeb2955e/draft_1.md)
   and its [accepted review](../../../aletheia/ed2a015d-fec5-448b-83c5-8207eeb2955e/review_1.md).
   Arbitrary complex amplitudes and proper subsets are allowed.

## 2. A forced full-rank cut outside three exceptional sites (proved using input 2)

Let $N$ consist of three sites and $R$ of the other five. Suppose

$$ f(x)=(-1)^{q_G(x)}g(x_N),\qquad |g|=1.$$

One-site phases may have been removed. If $2^{-8}f$ is AME, then for
some two-set $T\subset R$,

$$ \operatorname{rank}G_{R\setminus T,T}=4. \tag{1} $$

**Proof.** Suppose not. For each of the ten pairs $T$ select a nonzero
$w_T$ supported on $T$ in that block's kernel. Up to an overall sign
the Pauli with label $(w_T,Gw_T)$ fixes the state: the translation
leaves $g$ unchanged, and
$q_G(x+w)+q_G(x)=q_G(w)+(Gw)\cdot x$. Local Pauli labels $(a,b)$
stand for $X^aZ^b$ up to phase, with commutation determined by
$a\cdot b'+a'\cdot b$. All selected labels commute by symmetry of $G$.
Every nonzero sum of the labels has site weight at least five: otherwise
the corresponding Pauli would have expectation of modulus 1, whereas
its trace on a containing four-set is zero and that marginal is scalar.

Each pair's label is supported inside $N\cup T$, so is nonzero at
**every** site of $N\cup T$. On $N$ the labels are pure $Z$, hence
commute locally. Two distinct pairs intersect in at most one site
of $R$, so global commutation implies local commutation everywhere.
At no site $a\in R$ can the four incident labels all be equal locally:
at any fixed site of $N$ they use only three nonzero $Z$ labels, so two
would agree there as well. Their sum, nonzero at the two distinct outer
endpoints, would then have weight at most $2+2=4$.

The ten labels span at least six dimensions. Fix a central vertex of
$R$. The four incident labels are independent by their four outer
endpoints. At each such endpoint quotient its local label space by
the line of its incident star label, and map into the direct sum of
these four quotients. All four star labels map to zero. Each of the
six remaining labels has image supported on at most two endpoints,
and the union of the image supports is all four by the preceding
paragraph. Thus the image has dimension at least two (in dimension
one all nonzero images coincide).

Choose six independent labels. At each site the isotropic local
span has dimension at most two by nondegeneracy of the four-bit
commutation form. Choose commuting Hermitian Pauli representatives
of a local basis of this span. For rank $r\le2$ every list of $r$
eigenvalue signs occurs with multiplicity $4/2^r$: expand the product
of the $r$ spectral projectors and use tracelessness of every nonempty
product. In a simultaneous local eigenbasis labelled by two bits the
local basis generators therefore act by the first $r$ coordinate
signs. The six global labels give six independent affine binary
equations on any nonzero coefficient; the map from labels to the
linear parts of these equations is injective by construction. This
puts the support in a dimension-10 affine subspace, contrary to input 2.
This proves (1).

## 3. A local dichotomy sufficient for exclusion (proved)

Use the unnormalized Walsh transform on $V=\mathbb F_2^6$ and set

$$
 C(u,b)=\sum_{x\in V}g(x+u)\overline{g(x)}(-1)^{b\cdot x}.
$$

For $i\in N$ let $U_i$ be its two-bit space, $B_i$ the other two
sites in $N$, and $D_i=B_i^\perp$ in the dual of $V$. For $0\ne u\in U_i$
let $S_i(u)$ be the set of restrictions $b|_{B_i}$ with $C(u,b)\ne0$.
Equivalently a frequency belongs to $S_i(u)$ if the Walsh sum over
$B_i$ of the derivative at that frequency is nonzero for **some**
fixed value on site $i$: the remaining transform on $U_i$ is invertible.

Each of the following suffices separately to exclude the state of §2.

* **Correction.** There exists a binary alternating matrix $H$ on
  $V$ such that $(Hu)|_{B_i}\in S_i(u)$ for all three $i$ and all
  three nonzero $u$ per site.
* **Complete projection.** For some $i,u$ as above, $S_i(u)$ is the
  entire 16-element dual of $B_i$.

For the first, add $H$ to $G$ on $N$ and multiply $g$ by $(-1)^{q_H}$,
leaving $f$ unchanged. This translates each derivative spectrum by
$Hu$, so all nine projected spectra now contain zero. By input 1 the
modified graph has a singular balanced cut; orient it so the row side
contains at most one site of $N$. A nonzero row kernel vector gives
a row displacement with constant graph ratio over the columns. If
its displacement on $N$ is zero the whole ratio is constant, impossible.
Otherwise it induces a nonzero $u$ at the sole exceptional row site.
The zero frequency belongs to the projected spectrum, so some choice
of that row letter gives a nonzero column sum, again impossible.

For the second, take $T$ from (1) and rows on $\{i\}\cup(R\setminus T)$.
There is a displacement supported on the rows, equal to $u$ at $i$
and with graph frequency zero on $T$: solve
$G_{T,R\setminus T}w=G_{T,i}u$ using rank four. The remaining column
frequency is some character on $B_i$, hence in $S_i(u)$. Summing over
$T$ gives a factor 16 and for some row letter the remaining sum is
nonzero, a contradiction. No sign or root-of-unity hypothesis was
used in §§2–3.

**Stronger necessary condition (proved).** In fact the complement
of every $S_i(u)$ must contain a full affine plane of four characters,
with the same direction space for all three nonzero $u$ at fixed $i$.
Indeed the above solutions $w$ form a translate of the two-dimensional
kernel $K$ of $G_{T,R\setminus T}$. The map $G_{B_i,R\setminus T}$
is injective on $K$: a nonzero vector in its kernel there would give
a displacement on $R\setminus T$ with constant phase ratio over all
columns of the same cut. The four solutions thus induce four distinct
frequencies, all necessarily absent. Choosing a linear right inverse
in the equation for $w$ shows that the translating frequency can be
chosen linear in $u$. This applies to **every** $T$ satisfying (1).

## 4. Every sign on three sites satisfies the dichotomy (computer-assisted exact)

**Theorem.** No graph sign times any sign on any three sites, times
arbitrary one-site phases, gives a full-support solution.

**Reduction and certificate.** Let $g=(-1)^F$ and use squarefree binary
polynomials. The dichotomy is invariant under adding a polynomial of
degree at most two to $F$ (translate spectra by the alternating polar
matrix, adjust $H$ by the same matrix). Translation of the input only
changes Walsh signs. An arbitrary invertible linear change transports
the direction and dual spaces contragrediently, and carries alternating
forms to alternating forms. Thus one may take representatives under
affine substitutions and quadratic additions **provided all direct-sum
decompositions into three two-planes are tested**, not just the original
coordinate grouping.

If the degree-six coefficient is 1, the weight of $F$ is odd by summing
its monomials. For any nonzero $u$ the number $m_u$ of unordered
$u$-pairs with unequal values is odd, because pairs with two ones
contribute an even number to the weight. Hence $C(u,0)=64-4m_u\ne0$.
Take $H=0$.

Otherwise the terms of degrees five and four can be brought to one
of the following lists of monomial masks (bit $j$ is variable $j$,
numbered from zero):

```
[]  [15]  [15,51]  [15,51,60]  [31]  [31,39]  [31,39,57]
```

Indeed the leading degree-$d$ component transforms as an exterior
$d$-form: after substitution the coefficient on distinct indices is
the corresponding minor in characteristic two, and repeated variables
drop degree. In dimension $n$ the $(n-1)$-forms identify with vectors
by contraction with a volume form and the $(n-2)$-forms with bivectors
by the same construction (invertible matrices have determinant 1).
The bivector normal form is a sum of disjoint coordinate pairs, by
splitting nonsingular planes off its alternating form on the dual.
Thus for degree at most four the rank in dimension six gives exactly
the first four choices. For degree five move its leading term to mask
31. Translation of the first five variables can remove all five
quartics confined to them: each translation bit toggles precisely
the quartic missing its variable. The remaining quartics have the
sixth variable times a cubic on the first five; use the bivector
normal form in dimension five on those five variables and then
re-clear any pure quartics by translation. This gives the last three
choices. Lower-degree terms in each case are unrestricted.

The saved [script](sign6_gpt63astra_r2.py) and
[output](sign6_gpt63astra_r2.out) complete the finite proof. Run
from this directory under PowerShell:

```powershell
& 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe' -B .\sign6_gpt63astra_r2.py
```

Do not disable assertions. Here is the audit of the enumeration:

1. `MON[m,x]` tests inclusion of mask $m$ in $x$. Right multiplication
   of a truth row by this matrix modulo two is also its inverse:
   intervals of the subset lattice have even size except at equality.
   For each high list `induced` takes maps $x\mapsto x+a(b\cdot x)+t$
   with $a\cdot b=0$ (the linear part squares to the identity), keeping
   only those preserving the high terms. Each gives an affine action
   on the 20 cubic coefficients; the translation of a cubic does not
   affect its cubic part. `orbits` starts with all $2^{20}$ singleton
   labels, joins roots only along these equivalences and compresses
   pointers. It need not exhaust the generators; stopping early just
   keeps extra representatives. Shuffling changes only the order.
2. `check` computes $C$ by a $64$-term integer dot product, and tries
   the $2^{15}$ alternating $H$ for $C(u,Hu)\ne0$ for every nonzero
   $u$. `images` applies an elementary off-diagonal pair by swapping
   the two indicated input bits and zeroing the others; `subset_xor`
   forms their sums. Success works for every decomposition. The seven
   high lists retain respectively 6, 15, 100, 6, 11, 37, 73 cubic
   representatives, with 2, 3, 6, 0, 1, 0, 0 failures of this stronger
   test. No rejection follows from such a failure alone.
3. `planes` lists the 651 planes by increasing nonzero triples
   $(a,b,a+b)$. The array `ab` identifies the annihilator of a sum
   of two planes by intersecting their dual masks; it returns $-1$
   unless the intersection is a plane. `valid` tests nondegenerate
   pairing of two planes. For increasing plane indices $a<b<c$,
   `decompositions` requires $a,b$ disjoint and $c$ pairing
   nondegenerately with $(a+b)^\perp$, exactly the direct-sum test
   (here $+$ on planes means subspace sum). It returns each summand
   with its dual $D_i$. The total is
   $651\cdot256\cdot35\cdot16/6=15,554,560$: after the first plane
   there are $2^{2\cdot4}$ complements, then 35 planes in that
   complement and $2^{2\cdot2}$ complements therein, divided by $3!$.
4. For signs the derivative is unchanged by translation by $u$, so
   $C(u,b)$ vanishes off $u^\perp$. In $D_i$ there is just one
   nonzero $\eta$ killing $u$, by nondegeneracy. The only possible
   lifts of $(Hu)|_{B_i}$ in $u^\perp$ are $Hu,Hu+\eta$. `packs`
   tests their disjunction, intersecting over the three $u$, and
   `test_splits` intersects the three resulting bitsets for the
   **same** correction. Each bit represents a tested matrix, not a
   floating-point score. Matrix ordering and the cap of 512 are for
   finding certificates only.
5. Exactly 40,320 triples of one representative (high list empty,
   cubic mask 12640 in lexicographic combination order) remain after
   these tests. The final `full` check tries every $b$ killing $u$
   in place of $Hu$, testing $C(u,b)\ne0$ or $C(u,b+\eta)\ne0$.
   This covers the 16 restrictions because every restriction has
   precisely two such lifts. The assertions verify a complete
   projection at **each** of the three sites in every remaining
   triple. Thus no untested triple is discarded.

The mask unions in unsigned 64-bit words sum distinct bits, including
bit 63. Ordinary transform and index calculations fit signed 32 bits:
Walsh sums have absolute value at most 64, and the largest cubic
index is $2^{20}-1$. This is a program-assisted proof, not a kernel
certificate. Together with §§2–3 this proves the stated family exclusion.

## 5. A different necessary condition on any phase assignment (proved using input 1)

Remove a graph sign and arbitrary one-site phases if desired. Choose
real arguments and expand in Walsh characters $\chi_s(x)=(-1)^{s\cdot x}$
on all 16 bits, so the residual phase is $\prod_s\exp(i\theta_s\chi_s)$.
A multiple of $\pi/4$ in $\theta_s$ may be transferred to a graph sign
and unary phases: $\exp(i\pi\chi_s/4)$ is a constant times
$(-i)^{s\cdot x}$, and the parity of a list of bits modulo four is
their sum minus twice the sum of their pair-products (expand the
product of $1-2x_j$ modulo eight). Delete such multiples, and let
$P$ be the set of nonzero remaining masks with coefficients not
divisible by $\pi/4$.

For every nonzero $u$ of site weight at most four take
$P_u=\{s\in P:s\cdot u=1\}$. For each minimal dependent subset $J$
of any $P_u$ form the binary equation

$$ \sum_{s\in J} e_s=|J|/2\pmod2. \tag{2} $$

All dependencies here have even cardinality by pairing with $u$.
**A solution of L2 requires (2) to be inconsistent**, for every such
choice of expansion. In particular some active circuit has length
$2\bmod4$, hence at least six, and there must be a collection of
circuits with each mask occurring evenly but an odd number of
lengths $2\bmod4$. The latter is the standard row-dependency
criterion for an inconsistent binary linear system.

Indeed if (2) is soluble, use shifts by multiples of $\pi/4$ to put
each coefficient in $(0,\pi/4)$ for $e_s=0$ or $(-\pi/4,0)$ for
$e_s=1$. Retain the resulting graph and ignore unary phases. Write
$h$ for the remaining phase product. In
$\mathbb E_x h(x+u)\overline{h(x)}$, each active factor is
$\cos(2\theta_s)-i\chi_s(x)\sin(2\theta_s)$; the other factors are 1.
Terms survive precisely for zero-sum subsets of $P_u$. Each is a
disjoint union of minimal dependencies by successive deletion, so
(2) holds for the subset as well. Thus every surviving term is positive:
the cosine factors are positive and the signs of the sines cancel
$(-i)^{|J|}$. The empty term alone is positive. But the resulting
graph has a singular cut by input 1. For its nonzero row kernel
vector $u$, row orthogonality forces the mean of this residual
derivative over the columns to vanish at every row, contradicting
its positive global mean.

**Consequence.** A graph sign times arbitrary complex phases of
independent blocks of at most **four binary linear forms** is excluded.
Here all the listed forms together must be linearly independent,
though their bit supports may overlap. Take arguments separately by
block. Any minimal dependence stays inside a single block and has
size at most five by rank. In an active set its size is even and at
least four, so exactly four. Then all $e_s=0$ solve (2). This extends
the noninterference criterion of [round 1](proof_gpt63astra_r1.md)
beyond independent active masks, and does not assume real signs.

## 6. Scope

The additional exploratory [cubic probe](cubic_probe_gpt63astra_r2.py)
and [output](cubic_probe_gpt63astra_r2.out) use exact binary elimination
on sampled cubics for the round-1 §6 system. They are not used in
the proof or an exhaustive exclusion. In particular failure of that
system or of (2) is not a witness. Arbitrary labels need not have the
three-site form, or an expansion with soluble (2). The main unsolved
case is a general flat dyadic phase satisfying all 35 tests. No
claim for all $k$, or even all signs at $k=256$, follows here.

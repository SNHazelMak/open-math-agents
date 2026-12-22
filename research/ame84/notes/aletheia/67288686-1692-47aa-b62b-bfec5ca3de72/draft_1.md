# R2.H1 at index two: no triples, and at most four binary periods

**Claim (partial).** Under `OpenQuantumProblem35.ame_8_4_open.R2.H1`,
$k=1$ is impossible. If $k=2$, the support has **minimum distance four**
and **at most four independent binary translation periods**. The number of
unexcluded period-subgroup frames of dimensions $0,1,2,3,4,5$ in this
calculation is respectively **1, 5, 60, 1,157, 23,501, 0**. The lists
`unresolved0.jsonl` through `unresolved4.jsonl` specify each remaining
frame by binary generators. This is a classification and partial elimination
of **period frames**, not a classification of all supports within them.
In particular it does **not** prove nonexistence at $k=2$.

| Result | Status |
|---|---|
| Disjoint-triple companion test | proved; a stronger argument below rules out its premise |
| No distance three, given balance and minimum distance at least three | proved, no phase or period hypothesis needed here |
| Degree-two and degree-three weight tests, and the reduction from their zero cases to the earlier four-clique obstruction | proved reductions |
| Four-clique obstruction for quaternary length eight | prior computer-assisted exact result, used explicitly |
| Orbit counts, absence of five-period supports, exclusions of four-period frames | computer-assisted exact |
| Numerical evidence | none used |

## 1. Assumptions and prior results

Write $V=(\mathbb F_2^2)^8$, using a bijection with four letters at each
site. Site weight counts nonzero two-bit blocks. For $k=2$, $C\subset V$
has 512 words, with two words on every prescribed assignment to any four
sites. H1 also requires matches of common columns for each pair of distinct
rows in each balanced cut, with the signed rectangle vectors in a single
lattice and all mapped to one by a common character to $\mathbb Z/2$.
No shared column is fixed, as its rectangle vector would vanish; hence
intersecting rows have the same two columns and every cut is a union of
squares. The character on the lattice, not a putative assignment of real
signs to individual words, is the hypothesis.

I use the accepted `d8f768c9-4aaa-496a-b2ab-b240658d4924/draft_1.md`
and `review_1.md`: §2 gives minimum distance at least three and the twin
transport lemma, §3 gives binary affine dimension at least 12. The $k=1$
contradiction is already immediate: after fixing two sites at a word, 15
other words give at most 15 agreements on the remaining sites but uniformity
requires $6(4-1)=18$. The **stronger, four-clique** part of the accepted
§5 enumeration is important here:

> For any binary four-space $D\le V$ whose nonzero elements have site
> weight at least five, there are no four distinct nonzero cosets modulo
> $D$ such that those four cosets and all their pairwise sums consist
> entirely of vectors of site weight at least five.

This is the previous exact count of zero four-cliques in 5,114 graphs;
the earlier exclusion of six periods alone would not suffice. The prior
`frames.py` in that draft directory reproduces the input result.

### The disjoint-triple companion test (proved)

At any root translate $C$ so $0\in C$. If $a\in C$ has support a triple
$D$, some $b\in C$ has support a triple in $D^c$, and $a+b\in C$.
Indeed the patterns $0_D,a_D$ have the same eight contexts on $D^c$ by
the accepted transport lemma. Each of the five context columns gives
a perfect matching by equality, since each symbol occurs twice. Their
union is bipartite: along an edge the difference of the two integral
pattern-difference vectors at its endpoints has character one; an odd
closed walk would telescope to zero with character one. The component
of zero has equal side sizes by any one matching, hence at most four
vertices opposite zero. Two of the five matches coincide, giving a
nonzero context with at least two zeros, and exactly two by the distance
bound. This gives $b$ and the shared fibre gives $a+b$. This is also
the cascade of the reviewed `8b1a2379…/draft_2.md` §3.1, now directly
under H1.

In particular, for $P\le P(C)=\{p:C+p=C\}$, forbid words of weight one
or two and nonperiod words supported in a four-side already containing
a nonzero member of $P$ (the zero fibre there is full). Close exclusions
under $P$. A weight-three member of $P$ lacking an allowed disjoint
triple excludes the frame. The implication also applies to any selected
triple, not just periods. Existence of a candidate companion does not
certify extendibility.

## 2. Stronger: no distance-three pair anywhere (proved)

For sites $S$, let $n_S(z)$ count the extensions of $z_S$ in $C$, and
put $F_S(z)=4^{|S|}n_S(z)/512$. Regard these as functions on uniform
$V$. Write $f_T$ for the exact-support-$T$ Fourier part of $F_{[8]}$.
Conditional averaging gives $F_S=\sum_{T\subseteq S}f_T$; the parts are
orthogonal. Balance gives $f_\emptyset=1$ and $f_T=0$ for $1\le |T|\le4$.
Write $E_T=\mathbb E f_T^2$. On five sites, $f_T=2n_T-1$ is odd everywhere,
so $E_T\ge1$. On **six** sites,

$$
f_U=8n_U-1-\sum_{\substack{T\subset U\\|T|=5}}(2n_T-1)
   =8n_U+5-2\sum_{\substack{T\subset U\\|T|=5}}n_T
$$

is also odd everywhere. Minimum distance at least three makes projection
on $U$ injective. Thus $n_U$ is zero or one and $\mathbb E F_U^2=8$.
Orthogonality now forces equality in

$$
8=1+\sum_{\substack{T\subset U\\|T|=5}} E_T+E_U\ \ge\ 1+6+1.
$$

Consequently every five- and six-site $f_T$ is pointwise $\pm1$.
In particular $n_T\in\{0,1\}$ for every five-set: no two words agree
on five sites. Four-site fibres have two words, so minimum distance
is exactly four. This argument repairs the unsupported inference about
distance three in the early `notes/findings.md`: the **pointwise odd
integer** constraint on six sites is essential, not merely nonnegativity
of an averaged Fourier energy.

For seven and eight sites projection is also injective. Subtracting the
energies of proper subsets from $4^{|T|}/512$ gives, individually,

$$
E_T=1,\ 1,\ 3,\ 19\qquad (|T|=5,6,7,8).
$$

A further local check: in any six-site projection a missing tuple has
exactly two or three Hamming neighbours there, by the formula for $f_U$.

## 3. Independent period-frame census

Translate to contain zero. Every letter permutation is affine on two
bits, so translation does not affect periods and the frame group is
$\mathrm{GL}(2,2)^8\rtimes S_8$. For a generator with $d$ rows record
each site's two-column span in $\mathbb F_2^d$. Equal spans correspond
to local changes of the two generators, including ranks zero and one
(lift a common image basis and complete with kernel bases). Thus frames
are multisets of eight subspaces of dimension at most two up to a
simultaneous $\mathrm{GL}(d,2)$ change of row basis.

`enumerate.cpp` does not use the team's BLISS, database or generators.
It starts with the earlier necessary tests: every nonzero parameter
has weight at least three, and no two independent ones vanish together
on four sites, else four words occupy one fibre. At a prefix reject
six zero sites of a nonzero parameter, or four sites annihilated by two
independent parameters. Both rejections persist on extension. The
`zero` masks index nonzero parameters; `e` collects those with at least
four zeros, and a four-site intersection containing two such parameters
detects the latter rejection. Keep full row rank at the end.

**Canonicalization.** Use the same ordered pool for all dimensions:
first the triples $(a,b,a\mathbin{\mathrm{xor}}b)$ with
$1\le a<b<a\mathbin{\mathrm{xor}}b<32$, lexicographically by $(a,b)$;
then singletons $1,\ldots,31$; then zero. IDs start at zero. Sort
each tuple by ID and minimize it lexicographically over row changes.
Any prefix of a minimum tuple is itself minimal, since adding the
remaining transformed sites and sorting can only lower the initial
entries. Duplicate sites are retained.

If the fixed span is $[0,k)$, $k=2^r$, the pointwise stabilizer of
the span can normalize a new exterior point to $k$, a line meeting the
span in point $a$ to $(a,k,a\mathbin{\mathrm{xor}}k)$, and a disjoint
line to $(k,2k,3k)$. These are the least possible images in each case,
by extending independent vectors to a basis. Internal sites are fixed.
`extensions` generates only these possibilities, skipping impossible
ranks. To check a sorted prefix, `smaller` tries every choice of the
next old site, maintaining a linear map from the span of old sites
already used onto $[0,k)$. Any strictly smaller attainable next ID
rejects; larger ones cannot improve on this branch. On ties, an internal
site requires no choice, an exterior point has one choice, an intersecting
line has two choices for the preimage of $k$, and a disjoint line six
ordered bases. Identical unused sites need be considered only once.
Thus every possible strict improvement is detected, with no arbitrary
full-rank or distinct-site assumption. Each minimal sorted tuple has
one construction path.

| $d$ | Initial orbits | Minimum weight at least four | Unresolved here |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 6 | 5 | 5 |
| 2 | 83 | 60 | 60 |
| 3 | 1,960 | 1,157 | 1,157 |
| 4 | 82,764 | 42,660 | 23,501 |
| 5 | 3,091,010 | 1,238,575 | **0** |

The second column agrees through rank four with the team's final
`progress.jsonl`; its rank-five frontier was incomplete at 398,634.
For rank five the initial prefix counts at lengths 1–8 were
3, 10, 40, 132, 1,022, 10,721, 176,233, 3,091,010.

## 4. Quotient weight polynomials and a zero-case obstruction

For $P\le P(C)$ of dimension $d=4$ or 5, let $K=P^\perp$ and
$Y=C/P\subseteq V/P$; $N=|Y|=512/2^d$ is 32 or 16. Set
$w(v)=|\{y\in Y:v\cdot y=1\}|$ for $v\in K$. The normalized Fourier
coefficient of $C$ is $\rho(v)=1-2w(v)/N$ on $K$ and zero off $K$.
Every nonzero $v$ of site weight at most four in $K$ has $w(v)=N/2$.
Call these vectors low. A nonzero vector with $\rho(v)\ne0$ must have
site weight at least five.

Whenever all weights are divisible by $2^{j-1}$,
$q_j(v)=(w(v)/2^{j-1})\bmod 2$ is a binary polynomial of degree at most
$j$, with zero constant. Indeed use the integer XOR expansion for each
evaluation coordinate on binary inputs: the coefficient on a nonempty
set $I$ is $(-2)^{|I|-1}$ times the product of the selected bits.
Coefficients of the summed polynomial are divisible by $2^{j-1}$ by
integer inclusion-exclusion on values. After division, degrees above
$j$ vanish modulo two. For $j\le2$ at $N=16$ and $j\le3$ at $N=32$,
these polynomials vanish on the low vectors. At the last indicated
level, $q_j(v)=1$ implies $|\rho(v)|\ge1/4$. By §2, on each exact
site set $T$ there can therefore be at most $16E_T$ such vectors.

### Why the final polynomial cannot vanish identically

Let $r=\dim\langle Y\rangle\ge 12-d$ and let $H$ be the binary code
of affine evaluations on $Y$, dimension $h=r+1$ since $0\in Y$.
It contains the constant one, and distinct positions are distinct
columns (the evaluations separate the points). The kernel $A$ of
linear evaluation in $K$ has dimension $16-d-r$. All of $A\setminus
\{0\}$ is high. A nonconstant evaluation with weight other than $N/2$
defines an active coset of $A$, unaffected by complementation. Sums
of affine evaluations correspond modulo constants to sums of the lifts.

If the final polynomial vanishes, all weights in $H$ are multiples
of $N/4$. The only weights are $0,N/4,N/2,3N/4,N$. Call a word of
weight $N/4$ a block, identified with its support. The number of blocks
is

$$
b=2^{h+1}/N-4.
$$

Indeed the mean over $H$ of $(N-2\,\mathrm{wt})^2$ is $N$ by distinct
columns; the two constants contribute $2N^2$ to the sum and the
$2b$ blocks and complements contribute $2b(N/2)^2$. Distinct intersecting
blocks meet in exactly half a block, since their sum has nonzero
weight below $N/2$.

* **$N=16$.** Doubly even implies self-orthogonal by the weight-of-sum
  formula. Hence $8\le h\le8$, $b=28$, and some point lies in at least
  seven blocks. Four such blocks and their pair sums are active.
  Here $\dim A=4$, contradicting the four-clique obstruction with $D=A$.
* **$N=32$.** Here $h\ge9$. Every block $B$ is an affine three-flat
  of the point set in $V/P$. Indeed restriction of $H$ to $B$ is doubly
  even (every intersection with $B$ has size divisible by four by the
  weight-of-sum formula). Its dimension is at most four by self-orthogonality
  and at least four since it contains constants and distinguishes eight
  points. So those eight points have affine dimension three and fill the
  flat.

  Through a point $p\in B$ there are at most 15 blocks including $B$.
  Each other such block meets $B$ in one of seven planes through $p$.
  Its other four points are a parallel plane in one exterior coset of
  the direction space of $B$. For a fixed intersection plane the exterior
  parts are disjoint. If only one plane occurs there are thus at most
  six other blocks. If two different planes occur, blocks using different
  planes already meet in two points in $B$, so must share two more
  outside it. Consequently **all** their exterior parts lie in the same
  eight-point coset, allowing at most two per plane. This proves the bound.

  Average incidence $b/4$ now gives $h\le10$. For $h=9$, $\dim A=4$
  and some point is in at least seven blocks; four again contradict
  the clique test. For $h=10$ the average is 15, so choose $B,p$ with
  equality. Take four further blocks $B_i$ with four different intersection
  planes. Now $\dim A=3$; extend it to $D$ by a lift of $B$. Use the
  four lifts of $B_i$ modulo $D$. Each $B_i$, $B+B_i$, $B_i+B_j$ has
  weight eight for $i\ne j$. Also $B+B_i+B_j$ is supported on the same
  16-point union of two cosets and is nonconstant on $B$ (different
  planes through $p$). Hence it has weight eight, not zero or 16.
  This checks both $A$-cosets of each required $D$-coset and its pair
  sums. They give four distinct nonzero vertices, again impossible.

Thus it suffices to exclude **nonzero** final polynomials once divisibility
through the preceding level is known.

## 5. Five periods: exact elimination

The scripts first choose pivot columns in the period generator. A vector
in $K$ is uniquely specified by its bits outside these pivots. For each
four-set $S$, eliminate its eight columns alone, tracking these free bits,
to obtain a basis of $L_S=K\cap V_S$ where $V_S$ denotes vectors supported
in $S$. The nonzero union of these spaces is precisely the low set.

1. `moments.cpp` computes the span in $\bigwedge^2 K$ of all $u\wedge v$
   for basis pairs within each $L_S$. Full rank 55 implies the low
   vectors span $K$, so $q_1=0$. The polar form of $q_2$ is alternating
   and vanishes on each such pair. Therefore full rank makes $q_2$
   linear and hence zero, impossible by §4. This eliminates **2,780,076**
   of the initial frames. Of the 310,934 deficient frames, §2 removes
   250,180 with triples, leaving **60,754**.
2. `quadratic.cpp` checks the low vectors span $K$ on all these frames
   (failure would be retained as code 99). It enumerates all nonzero
   polar forms in the computed nullspace, choosing the linear part
   uniquely by vanishing on a low basis. Specifically `Lin` reduces a
   vector to zero by that basis while XORing its square-free quadratic
   monomials with those of the basis vectors used. Pairing this residual
   with the polar coefficients gives $q_2$. Check every low vector and
   the upper bound 16 on every exact six-site set. **60,703** frames
   have no candidate. On the remaining **51**, the maximum surviving
   polar rank is two for 48 frames and six for three frames.
3. `graph.cpp` reruns stage 2 there and checks **65** surviving
   (frame, polynomial) pairs. Choose a four-dimensional $L_S$ of low
   characters and complete its basis in $K$. Vanishing Fourier sums
   on $L_S\setminus\{0\}$ mean the 16 points of $Y$ project **bijectively**
   onto the four evaluation bits $x$, by Fourier inversion. Thus $Y$
   is a graph $x\mapsto F(x)\in\mathbb F_2^7$, $F(0)=0$. For each nonzero
   seven-bit $t$, enumerate all even-weight 16-bit tables $f_t$ with
   $f_t(0)=0$ for the putative $t\cdot F(x)$. For each four-bit $a$,
   $\mathrm{wt}(f_t+a\cdot x)$ must equal eight if the corresponding
   character is low, and its half-weight parity must equal $q_2(a,t)$
   in every case. Assign tables to seven independent $t$'s and check
   every implied XOR table against its constraints as soon as determined.
   The ordering score selects a basis only. Exhaustion in any one chart
   suffices; a budget exit would skip the chart, **not** exclude a frame.
   Result: **65 exhausted, zero charts skipped**, 4,188 search visits.
   `audit.py` also directly enumerates the low characters by scalar
   products, eliminates all 66 linear and quadratic coefficients together,
   and searches with a separate Python implementation and a different
   choice of chart/basis and branch order. On these 51 frames it again
   finds and excludes exactly 65 candidates. It checks each exported
   residual generator set for minimum distance, the four-site cap and
   duplicate rows of the list; it does not independently regenerate the
   whole orbit census.

This eliminates all five-period subgroups regardless of additional
periods. The new computation needs no SAT result, DRAT trace, or assumption
about the unexplored suffix of the team's catalogue.

## 6. Four periods: partial elimination

`cubic.cpp` uses the 12 free bits. Evaluate all 298 nonconstant square-free
monomials through degree three on the low vectors, with the first 78
columns through degree two. Eliminate with leftmost pivots. On all
42,660 frames of minimum weight four or more the first 78 columns are
independent (otherwise code 100). Thus $q_1=0$ and then $q_2=0$, so
$q_3$ is defined. Back-substitute with independent bits on the free
columns; this expresses $q_3(v)$ linearly in the parameters at each
$v\in K$. Test the per-support bounds $16,16,48,304$ of §4. Dimension
above 20 is **retained**, not excluded. The zero polynomial is impossible
by §4.

| Result | Frames |
|---|---:|
| Zero-dimensional polynomial space | 6,957 |
| Positive dimension through 20, no admissible nonzero polynomial | 12,202 |
| At least one passing polynomial, dimension through 20 | 23,348 |
| Dimension above 20, not searched | 153 |

`cubic.out` encodes exclusions by nullity, passing cases by 50 plus
nullity, and skipped cases by 101. No passing polynomial is claimed
realizable by a support.

## 7. Reproduction, evidence and gap

Run sequentially from this draft's directory in PowerShell:

```powershell
.\reproduce.ps1
```

`build.ps1` uses MSVC and the Windows SDK as in the team environment,
with build scratch files local to this directory. The replay uses at most
six foreground OpenMP threads and the supplied Python 3.12, standard
library only. Keep assertions enabled. All elimination and count tests
use integer arithmetic. The only floating-point search heuristic orders
independent vectors in the final rank-five chart and affects no constraint.
This is ordinary compiled-code evidence, not a Lean proof.

The binary streams are regenerated locally: eight site-ID bytes per
frame. SHA-256 of `rank5.bin`:
`7a2d5bfc4ee0e67b765a6a2e2d6a5a417826d101d9da645f47911e7942015a39`;
of `unresolved4.bin`:
`5d8cd0db95dc9b7e2385e6b621c0fbf4644f9b17d8c560c477dd165bb6c42ea5`.
In the exported JSON lines each number is a generator row with site $i$
in bits $2i,2i+1$ starting at zero; use the first two vectors of a
line as columns, padding deficient ranks by zero. `[]` is the trivial
period space. The files list the exact residual of these tests. Subgroup
conditions overlap: if classifying by **exact** period dimension, use
the orbit of the entire period group. If merely requiring a specified
subgroup, each exclusion applies to every supergroup as well.

Sources checked include the prior-work board and saved agent brief,
`notes/findings.md`, the reviewed twin and star drafts (`8b1a2379…`,
`ad81df6b…`, `5be78e46…`), the accepted small-multiplicity draft and
review, and the `bdeac5f1…` team's notebook, scripts and progress records.
The earlier run's 243 checked UNSAT statuses were all rank five and are
covered independently; no solver status is needed here.

**Gap.** The residual includes the trivial group, so there is no general
index-two exclusion. Nothing forces an arbitrary support to have even
one period. H1 has no imposed small-multiplicity cutoff; $k\ge3$ is not
addressed. This does not settle H1 or AME(8,4).

# R2.H1: small multiplicities and the binary period obstruction

**Claim.** There is no witness to `OpenQuantumProblem35.ame_8_4_open.R2.H1`
with $k=1$, or with $k=2$ and at least six independent binary translation
periods. In the latter exclusion even the matching and parity hypotheses
can be dropped. The general $k=2$ problem is **not** decided.

| Result | Hypotheses | Status |
|---|---|---|
| $k=1$ impossible | balance | proved |
| At $k=2$, no distance one; at most one distance-two neighbour per word | balance | proved |
| No distance two; a distance-three pair has identical eight-context fibres | $k=2$, balance and the H1 matches with their **common** parity character | proved |
| Binary affine dimension at least 12, binary period dimension at most 6 | $k=2$, balance | proved using a cited additive-code theorem, also independently covered by the exact computation below |
| Binary period dimension at most **5** | $k=2$, balance | computer-assisted exact |
| Two particular counter CNFs are unsatisfiable | specified check matrices, translated root and short-distance restrictions | computer-assisted exact, auxiliary only |

There is no numerical inference here. These are mathematical arguments and
integer computations, not a Lean formalization or a proof of the root problem.

## 1. What the reduction requires

I checked `steps[].statement` for the [API step](https://lefttosolve.com/api/problems/OpenQuantumProblem35.ame_8_4_open)
against `def H1` in the [published Lean reduction](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean)
on 2026-12-22. The API statement occurs verbatim (UTF-8 SHA-256
`f3d9d75c5aba012c2be94497d5ed65bf96099d433abb47aebce9fec30d6ce62c`).
Write $Q=\{0,1,2,3\}$. The hypotheses on the existential data are:

* **Balance.** A set $C\subseteq Q^8$, $k\in\mathbb N$, $k>0$,
  $|C|=256k$. For each permutation of sites and each assignment of the first
  four sites in that order, exactly $k$ assignments of the last four yield
  words in $C$. Equivalently all 70 choices of the row four-set are required
  (35 unordered cuts, both orientations); within-side orders only relabel.
  Thus every specified $j$-site assignment for $0\le j\le4$ occurs
  $k4^{4-j}$ times, by summing over extensions.
* **Matches.** With $e_x$ the integral standard basis vector at word $x$,
  a single subgroup $L\le\mathbb Z^{Q^8}$ and homomorphism
  $g:L\to\mathbb Z/2$ work simultaneously. For each permutation and
  distinct row pair $a,a'$, there is a permutation $\sigma$ of **all** 256
  columns. Writing $x=(a,b),y=(a',b),u=(a,\sigma b),v=(a',\sigma b)$
  in this cut's order, $x,y\in C$ iff $u,v\in C$; if so,
  $e_x-e_y-e_u+e_v\in L$ with image $1$ under $g$.

On the shared columns $\sigma$ has no fixed point: otherwise the relation
is zero. In fact each cycle there has even length, since summing its relations
telescopes to zero. This does not assume that $\sigma$ itself is an
involution. For $k=2$ intersecting rows therefore have the same two
columns, exchanged by $\sigma$. Both column degrees are two, so every cut
graph is a disjoint union of $K_{2,2}$'s and all its rectangles have odd
relations. The converse at $k=2$ holds if these rectangles admit one such
$L,g$: swap the two common columns and fix all others, or use the identity
when none are common. No extension of $g$ to the full integer lattice, real
sign labelling, or invocation of H2 is needed.

## 2. Shortening and transport (proved)

**Shortening.** Fix two coordinates of a word $x$ to their values in $x$.
For $k=1$ there are 15 other words in the shortened array. Each agrees with
$x$ on at most one remaining site, else there are two completions on four
sites. But the total number of agreements is $6(4-1)=18>15$.

For $k=2$ let $a_j$ count the other words agreeing on exactly $j$ of the six
remaining sites. Counting words, single agreements and pairs of agreements
gives sums $31,6(8-1)=42,\binom62(2-1)=15$ against $1,j,\binom j2$,
respectively. Thus

$$
a_0+a_3+3a_4+6a_5=31-42+15=4.
$$

Shortening on any two agreements of a distance-one pair would give
$a_5\ge1$, impossible. Two short neighbours at distance two from the same
word would even agree with it on at least four common sites, contradicting
the fibre cap of two.

**Transport lemma.** Fix a set $D$ of $d=2$ or $3$ sites and two assignments
$p,q$ differing at each of them. On $E=D^c$ let
$U_p=\{w:(p,w)\in C\}$ and $W=U_p\cap U_q$. Suppose $W\ne\varnothing$.
For each $(4-d)$-set $R\subseteq E$, every restriction $w|_R$ occurring in
$W$ occurs there exactly twice. Indeed the rows $(p,w|_R),(q,w|_R)$ on
$D\cup R$ share a column, hence share both. This is a perfect matching on
$W$ preserving $R$. Join all such matching edges, allowing repeated labels.
Define $b_w=e_{(p,w)}-e_{(q,w)}$. On each edge $ww'$,
$b_w-b_{w'}\in L$ has $g$-value one (reversing sign does not matter).
Around a closed walk these differences sum to zero, so there is no odd
closed walk. Each component is bipartite with equal side sizes, since
each individual matching restricts to a perfect matching there.
It is the **differences** that lie in $L$, not necessarily $b_w$.

**Distance two.** Suppose $d=2$. Fix a component and write $X,Y$ for its
sides, $|X|=|Y|=m>0$. Distinct contexts in $X$ agree on at most one site,
since two agreements would match them. Any two distinct contexts in $W$
agree on at most three sites: four agreements put at least three words
$(p,w),(q,w),(p,w')$ in one four-fibre. For each of the six sites $i$ and
symbols $s$, the counts $c_{is}$ on $X$ and $Y$ coincide by a matching
preserving $i$. Let $t(x,y)$ count context agreements. Every $x\in X$
has exactly one opposite match for each of the 15 pairs of sites. Thus

$$
15m=\sum_{x\in X,y\in Y}\binom{t(x,y)}2
\le\sum_{x\in X,y\in Y}t(x,y)=\sum_{i,s}c_{is}^2
\le 6m+m(m-1).
$$

The final inequality counts ordered pairs within $X$, including the
diagonal. Hence $m\ge10$. Cauchy gives $\sum c_{is}^2\ge6m^2/4$, forcing
$m\le10$. At $m=10$ even the most even integer split at one site
$(3,3,2,2)$ contributes 26, so the sum is at least $156>150$. This excludes
distance two. The bipartition was essential to this proof; it was not
deduced from three-corner closure alone.

**Distance three.** Now $d=3$. Each of $U_p,U_q$ has eight contexts, with
each symbol twice at each site. Distinct contexts in $U_p$ agree on at
most two of their five sites by the distance bound just proved. The five
single-site matchings in $W$ thus give at least three distinct neighbours
at every vertex. Each side of any component has size at least three,
so its order is six or eight. If six, its symbol counts at each site are
even by the corresponding matching; the other two contexts of $U_p$ must
then agree at every site, impossible. Hence $U_p=W=U_q$ with size eight.
This is a statement conditional on an actual distance-three pair, not an
assertion that there are none.

## 3. Fourier restriction and dimension (proved)

Choose a bijection $Q\simeq\mathbb F_2^2$ at each site, and set
$V=(\mathbb F_2^2)^8$. Site weight counts nonzero two-bit blocks.
Every permutation of four letters is affine in two bits
($|\mathrm{AGL}(2,2)|=24$), so these dimensions do not depend on the
labellings. Translate $C$ to contain zero. Its binary affine dimension
is now $\dim\langle C\rangle$ and its period space is
$P(C)=\{t\in V:C+t=C\}$, a binary subspace. Use binary dot products to
identify the dual with $V$. Balance kills the sum of $(-1)^{v\cdot x}$
over $x\in C$ for every nonzero $v$ of site weight at most four, by
uniformity on the sites involved.

**Additive-code input.** No binary seven-space in $V$ has minimum site
weight at least five. Its $2^7=4^{3.5}$ words would form an additive
quaternary code of length eight. Distance at least six would allow
injective projection to three sites, impossible, so the distance would
be five. This contradicts $n_{3.5}(3)=7$ in
[Kurz, *Optimal additive quaternary codes of dimension 3.5 and 4*, Def. 2.1 and Thm. 4.1](https://arxiv.org/html/2410.07650v4#S4.ThmTheorem1)
(the exceptional $t=1$ value for $31t-28$). Independently, a seven-space
would give a seven-clique for **any** four-subspace of it, excluded in §5.
Thus the computation can replace this citation without circularity.

Suppose $\dim\langle C\rangle\le11$. Choose a five-space
$A\subseteq\langle C\rangle^\perp$ and put $H=A^\perp$. On $H$ let
$f=1_C$ and normalize its Walsh coefficients by $|H|^{-1}$. The character
group of $H$ is $V/A$ and $\widehat f(0)=512/2048=1/4$. Every nonzero
element of $A$ has site weight at least five, since its sum on $C$ is
512. For every nonzero frequency with nonzero coefficient (**active**),
every representative likewise has site weight at least five. Two distinct
active nonzero frequencies cannot have active sum: lifting them and adjoining
$A$ would give the forbidden seven-space (its four $A$-cosets are precisely
those just checked). Some nonzero $s$ is active by Fourier inversion since
$f$ is not constant. But $f^2=f$ gives

$$
\widehat f(s)=\sum_t\widehat f(t)\widehat f(s+t)
=2\widehat f(0)\widehat f(s)=\tfrac12\widehat f(s),
$$

a contradiction. Thus $\dim\langle C\rangle\ge12$. Seven independent
periods would partition $C$ into four cosets of their span, one the zero
coset, giving dimension at most $7+3=10$. Hence $\dim P(C)\le6$ so far.

## 4. Why six periods force a seven-clique (proved reduction)

For a binary four-space $D\le V$ of minimum site weight at least five,
call a coset **good** if every element has site weight at least five.
In the graph $G_D$ the vertices are good cosets, and two are adjacent
when their sum is good. The zero coset is not a vertex.

Take any six-space $P$ of periods. In $V/P$, $C/P$ consists of eight
distinct points, say $0,z_1,\ldots,z_7$. Their rank $r$ satisfies
$6\le r\le7$ since $\dim\langle C\rangle=6+r$. Evaluation gives

$$
T:P^\perp\longrightarrow\mathbb F_2^7,\quad v\longmapsto
(v\cdot z_i)_{i=1}^7,\qquad A=\ker T,\quad \dim A=10-r .
$$

Representatives of the points do not matter because $v\in P^\perp$.
The character sum on $C$ equals $64(8-2|T(v)|)$, where $|\cdot|$ now
counts **bits** in the seven-mask. Consequently every nonzero $v$ with
$|T(v)|\ne4$ has **site** weight at least five. We construct $D$ and
seven vertices by specifying preimages; a mask denotes its set of ones.

* **$r=7$.** Evaluation is onto. Set $D=T^{-1}(\langle e_1\rangle)$,
  of dimension four, where $e_i$ here are binary unit masks. Use the
  six singletons $e_2,\ldots,e_7$ and the all-ones mask as shifts.
  They are distinct and nonzero modulo $\langle e_1\rangle$. They
  and their pairwise sums have weights $1,7,2,6$ before toggling the
  first bit and $2,6,3,5$ after toggling it. Neither $D\setminus\{0\}$
  nor any required coset has a weight-four evaluation.
* **$r=6$.** The eight augmented vectors $(1,z)$ have rank seven, so
  there is one nontrivial affine dependence. Its support has even
  size and is not a pair, hence has size 4, 6 or 8. If necessary
  translate by another support point and relabel, which preserves the
  rank, periods and balance. Evaluation has image the hyperplane of
  masks even on the dependence (the zero point contributes zero);
  inclusion follows by the relation and equality by rank. Set $D=A$.
  * For size 4 or 6 put zero and $z_7$ **outside**, and $z_1,z_2,z_3$
    inside. Take all seven nonzero combinations of
    $e_1+e_2,e_1+e_3,e_7$. They and their distinct pair sums are in
    the image and have weight at most three.
  * For size 8 take the six $e_1+e_i$ for $2\le i\le7$ and
    $e_2+\cdots+e_7$. These and all distinct pair sums have weight two
    or six, hence lie in the image and avoid four.

In each case lift the seven shifts within $P^\perp$ and take their
$D$-cosets. All required weight tests hold on **whole** cosets, not
just their chosen lifts. This proves the necessary clique condition.

## 5. Independent exhaustive check (computer-assisted exact)

`frames.py` does not import the search code or use the earlier list of
representatives. Instead of testing multiplicities against the whole
group on every prefix, it uses **two complementary distinguished sites**
and canonicalizes the remaining tail. It counts all cliques through size
seven without degree peeling.

**Equivalence.** Write a binary generator of $D$ as four rows with eight
two-column blocks. Record their column spaces $S_i\le\mathbb F_2^4$.
The equivalence on codes is the action of
$\mathrm{GL}(2,2)^8\rtimes S_8$ (local linear isometries and site
permutations); on generators one also changes the row basis by
$\mathrm{GL}(4,2)$. Two blocks with the same column space give surjections
from the same two-space onto that space. Choosing lifts of a common image
basis and completing by kernel bases gives an invertible change of domain,
also for ranks zero and one. Thus the orbits are precisely multisets of
eight spaces modulo simultaneous $\mathrm{GL}(4,2)$, with repeated sites
allowed. These operations preserve the coset graph up to isomorphism.
There are 35 two-spaces, 15 one-spaces and the zero space. Every nonzero
row multiplier vanishes on exactly the sites contained in its orthogonal
hyperplane. Hence the condition is that each of the 15 hyperplanes contains
at most three sites, counted with multiplicity; this also enforces full rank.

**Why the distinguished pair always exists.** Write $m$ for the number
of two-spaces. A two-, one-, or zero-space contributes respectively
$3,7,15$ hyperplane incidences. Since $3m+7(8-m)\le45$, $m\ge3$.
For $m=3$ the other five must all be one-spaces. The seven hyperplanes
through one of these would contain at least $7+4\cdot3+3\cdot1=22$
incidences (each other one-space contributes at least three and each
two-space at least one), exceeding 21. So $m\ge4$.

If the two-spaces pairwise intersect nontrivially, they either all lie
in a common hyperplane or all contain a common one-space. Indeed take
two distinct ones with intersection $p$ and sum $B$ (if all coincide
the assertion is immediate). Any other meeting both but not containing
$p$ lies in $B$; any one outside $B$ then meets $B$ just in $p$ and
cannot meet that other one. The first alternative violates $m\ge4$
and the cap. In the second, among the seven hyperplanes through $p$
each site of any rank contributes at least three incidences, giving
$24>21$. Thus there are two disjoint two-spaces, necessarily complementary.

**Canonical form and exhaustive generation.** Number nonzero four-bit
vectors by integers 1 to 15. Order two-spaces by their sorted triples
lexicographically, then one-spaces by their vector, then zero. Use zero-based
site IDs. Distinguish any ordered complementary pair and send it to
$E=\langle1,2\rangle,F=\langle4,8\rangle$. Sort the six remaining site
IDs and take the lexicographic minimum tail over all choices of pair and
all maps sending it to $(E,F)$. The script enumerates inverse maps by
ordered bases of the four-space: $15\cdot14\cdot12\cdot8=20160$ maps,
560 ordered complementary pairs, $6^2=36$ maps per pair. This covers
every admissible normalizing transformation. Equal canonical tails give
equivalent multisets, and equivalent multisets have identical minima.

Start at $(E,F)$, append nondecreasing tail IDs, reject any hyperplane
overload, and require the current tail itself to be minimal by the same
rule, allowing the distinguished pair to change. This last pruning is
safe: a strictly smaller normalized prefix could be extended by the
images of the omitted sites; the first prefix-length entries after sorting
could only decrease further. That would improve the full canonical tail.
Each resulting tuple has just one path in the recursion. Prefix counts
for total lengths 2 through 8 are **1, 7, 53, 241, 872, 2484, 5114**.

| Numbers of sites of ranks $(2,1,0)$ | Orbits |
|---|---:|
| (4,4,0) | 3 |
| (5,3,0) | 100 |
| (6,1,1) | 4 |
| (6,2,0) | 927 |
| (7,0,1) | 39 |
| (7,1,0) | 2257 |
| (8,0,0) | 1784 |
| **Total** | **5114** |

**Graph check.** Use the first two nonzero vectors of each two-space as
columns, padding smaller ranks with zeros. Generate all 16 words and
check the minimum nonzero weight and bijection onto the distinguished
four bits. Every coset then has exactly one representative with those
bits zero, indexed by its remaining 12 bits. For each of 4096 representatives
test the weights after XOR with each word of $D$. Their good flags give
adjacency by XOR of the indices. Starting with the sorted vertices, extend
a clique by each possible next vertex, retaining only later common
neighbours. Each clique has a unique increasing ordering; at every depth
the pool size counts the one-vertex extensions. A complete seven-vertex
control checks the recursion against all seven binomial coefficients.

| Summed over the 5114 representative graphs | Count |
|---|---:|
| Vertices | 2,186,965 |
| Edges | 11,124,873 |
| Triangles | 7,243,339 |
| Cliques of size 4, 5, 6, 7 | **0 each** |

Only after enumeration, the script compares the histogram of
`(vertices, edges)` against the complete `six_frame` sequence preceding
`six_done` with empty `after` in the second team's `progress.jsonl`.
All 4881 distinct histogram keys and their multiplicities agree. The
anchored canonical byte stream has SHA-256
`22ebe052fc0439019e6532c2edf6644a2256acaa9a5a86e3debe8432f897910e`;
different conventions mean the earlier unanchored digest is not expected
to match. The graph test is necessary, not sufficient. The zero count
combined with §4 excludes **every** six-period balanced array at $k=2$.

## 6. Independent replay of restricted solver certificates

`traces.py` regenerates the two initial formulas from the `checks` arrays
recorded in `satcheck.jsonl` and `progress.jsonl` of
`teams\885f9caf-6207-4f8d-a41c-d58eac95449e\r2-support`. It does not
run a search, import the team's code, or append any model-blocking clause.
The check rows, in order from high syndrome bit to low, are

```
43522 18049 54536 9796 48416 57808 11855 46764 6720 49173
43522 22657 29960 40580 18080 65360 10497 23060 34297 46844 52944
```

In each case let $B:V\to\mathbb F_2^d$ be the check map, with consecutive
bit pairs as sites and rank $d$ checked by its image. Variables $s+1$
select whole cosets of $\ker B$, indexed by syndrome $s$. Translation to
contain zero preserves all hypotheses (relabel rows, columns and basis
vectors), so include the root and forbid syndromes of nonzero words of
site weight at most two by §2. For each four-set of free sites the image
$J$ of its coordinate subspace has size 128 or 256. Each four-site
fibre maps to some $s+J$, with each syndrome repeated $256/|J|$ times.
Surjectivity ensures every coset arises. Thus exactly $|J|/128$ variables
must be true in each such coset. Enumerate four-sets lexicographically,
deduplicate equal $J$ in first-occurrence order, take the least uncovered
coset representative and XOR it with the sorted elements of $J$.
PySAT sequential counters impose equality for the first partition and
upper bounds for the others: each partition's total quota is $2^d/128$,
so these upper bounds must all be attained. Auxiliary variables start
above previous IDs. The certificate check is for these regenerated
formulas (trusting the stated PySAT counter encoding for the interpretation).
As a separate check, `compare_cnf.py` calls the original `search.sat`
in replay mode with an in-memory comparator. Both regenerated sequences
agree **clause for clause, including literal order**, with that encoder.

| Trace `proof-*.drat.gz` | $d$ | Partitions | Variables | Clauses | Lines | Additions | Root conflict at addition |
|---|---:|---:|---:|---:|---:|---:|---:|
| `1797931494544916100` | 10 | 66 | 133104 | 329945 | 161485 | 45139 | **27623** |
| `1797938531946658700` | 11 | 64 | 251984 | 627137 | 166391 | 40921 | **24744** |

**Check performed.** Both streams parse through the final empty clause.
The checker retains all clauses (ignores deletions) and verifies additions
in order by reverse unit propagation: assume all literals of the candidate
false, require a propagation conflict, undo the assumptions, then admit
the clause. This is sound because a successful test proves logical
entailment by the retained formula. Permanent units lead to contradiction
already at the additions shown, numbered from one. Thus these prefixes
are sufficient certificates of UNSAT; the suffixes were not individually
tested for RAT under the original deletion schedule. Ignoring deletions
is justified for this RUP argument, not a general RAT rule. `traces.out`
includes compressed-file and regenerated DIMACS-body hashes. The second
matrix only addresses **one** five-dimensional kernel of periods, the
first one six-dimensional kernel already covered by §5.

## 7. Reproduction, audit and remaining gap

From `research\ame84` in PowerShell, run sequentially (one computational
thread, no background jobs; Python 3.12, NumPy 2.5.5, Numba 0.68.1,
python-sat 1.9.dev25):

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d = 'notes\aletheia\d8f768c9-4aaa-496a-b2ab-b240658d4924'
& $py -B "$d\frames.py"
& $py -B "$d\traces.py"
& $py -B "$d\compare_cnf.py"
```

The captured outputs are `frames.out`, `traces.out` and `compare_cnf.out`.
These computations are finite, exact and independent of solver timings. They rely on the
ordinary Python/NumPy/Numba runtime, not a verified proof kernel.

**Referee notes.** Sources considered were `notes\prior_work_board.md`,
the saved `board_prior_notes_2026-12-10.txt`, `notes\findings.md`, the
reviewed Aletheia drafts (especially `8b1a2379…` §3.1, `ad81df6b…` §1
and `nogo-index12` §3, all draft 2 with their reviews), and the notebooks,
scripts, progress and conference records of `822f0621…` and `885f9caf…`.
The distance proofs use the reviewed transport counts with a direct
H1 lattice justification. The old suggestion that MacWilliams alone
forces no distance-three neighbours is not used; the second conference's
phrase “distance-three exclusion” must instead read *propagation*.
The earlier incomplete runs do not establish exhaustion. The new
enumeration uses a different normal form and checks the stronger absence
of four-cliques. No floating-point score, timeout, or sampled frame
count enters the proof.

**Gap.** A $k=2$ witness of affine dimension at least 12 with zero to
five independent periods has not been excluded in general. Neither
balance nor these computations establish that every support has many
periods. H1 imposes no small-$k$ cutoff (the finite column count gives
only $k\le256$); $k\ge3$ is untreated here. The reduction is sufficient
for constructing a state, not asserted necessary. Nothing here refutes
R2.H1 or settles existence of AME(8,4).

# R2.H1 has no witness of multiplicity at most two

**Theorem (computer-assisted exact).** In the body of
`OpenQuantumProblem35.ame_8_4_open.R2.H1`, adjoining $k\le2$ to the
conditions on the existential witnesses makes the proposition false.
Equivalently, any witness to H1 must have $k\ge3$.

The qualification about symmetry matters. `0-00001` **does** impose a
root and symmetry breaking. It need not accept the original labelling of
a putative witness. **Every** witness at $k=2$ would, however, have a
translated and relabelled representative giving a model of this very CNF.
The specified subgroup is $\{0\}$, not an assertion that there are no
other periods. I independently reconstructed the formula, matched its
SHA-256 and verified its binary DRAT proof. This one contradiction suffices.
The other four replays are redundant.

| Step | Status |
|---|---|
| $k=1$ impossible; $k=2$ implies a model of the rank-zero CNF | Proved below |
| The specified CNF is unsatisfiable; four further certificate replays | Computer-assisted exact; ordinary programs, not Lean kernel checks |
| Numerical evidence | None used |

**Gap at the original problem.** H1 does not require $k\le2$. This does
not refute H1, establish or refute H2, or decide AME(8,4). There is no
reduction of the general existence question to these small multiplicities
here. In particular, no search budget, failed phase fit, or SDP is evidence
for the theorem.

## 1. The exact target and sources

`statement.py` retrieved the [public problem API](https://lefttosolve.com/api/problems/OpenQuantumProblem35.ame_8_4_open)
step by **id** and compared its `statement` with the body of `def H1` in
the [published reduction](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean).
The UTF-8 statement SHA-256 is
`f3d9d75c5aba012c2be94497d5ed65bf96099d433abb47aebce9fec30d6ce62c`;
the raw Lean file SHA-256 at the check is
`5f47f68b69d9bc8615c16a20ac90deffd805fe8b97f92d4a217b88715f021940`.
The matched statement is:

```lean
let e := fun x : Config 8 4 => Finsupp.single x (1 : ℤ)
  let atCut := fun (π : Equiv.Perm (Fin 8)) (a b : Config 4 4) =>
    permuteConfig π (combineFirst (n := 8) 4 (by decide) a b)
  ∃ (C : Finset (Config 8 4)) (k : ℕ), 0 < k ∧ C.card = 256*k ∧
    (∀ π a, (Finset.univ.filter (fun b => atCut π a b ∈ C)).card = k) ∧
    ∃ (L : AddSubgroup (Config 8 4 →₀ ℤ)) (g : L →+ ZMod 2),
      ∀ π a a', a ≠ a' → ∃ σ : Equiv.Perm (Config 4 4), ∀ b,
        let x := atCut π a b
        let y := atCut π a' b
        let u := atCut π a (σ b)
        let v := atCut π a' (σ b)
        ((x ∈ C ∧ y ∈ C) ↔ (u ∈ C ∧ v ∈ C)) ∧
        (x ∈ C → y ∈ C → ∃ h : e x - e y - e u + e v ∈ L, g ⟨_, h⟩ = 1)
```

Thus $C$ is a set of $256k$ eight-letter words over four symbols, not a
multiset. Balance holds on every four-set, in both orientations of each
cut, because all permutations are quantified. An assignment on $j\le4$
sites has $k4^{4-j}$ extensions by summation. There is **one** subgroup
$L$ of the integral free module on words and **one** additive character
$g:L\to\mathbb Z/2$ for all cuts and row pairs. The permutation of the
columns can depend on the cut and row pair. The integer $k$ here is the
existential variable, not a step metadata field.

The board brief, `notes/prior_work_board.md` and `notes/findings.md` are
background, not assumptions. The relevant reviewed drafts and referee
reports in `notes/aletheia` are `d8f768c9-4aaa-496a-b2ab-b240658d4924`
(shortening and transport), `67288686-1692-47aa-b62b-bfec5ca3de72`
(six-site argument and referee diagonal obstruction), and
`589640b1-f10e-466e-ab37-7a8572dea4aa` (subgroup filters and containment).
I give the required arguments below so no period census or prior solver
result is a premise. The two `k2-eight` notebooks and encoders are in
`teams/eac9d50a-ca2e-46cc-8cc7-a0aea05ea898` (early) and
`teams/fb91b42f-77e7-405e-bf31-51cc6e45a963` (late).

## 2. Balance, squares and distance (proved)

At $k=1$, fix two coordinates of a word. Each of the other 15 words in
this fibre agrees with it at most once on the six remaining sites, by
four-balance. But the number of agreements there is $6(4-1)=18$. This is
impossible. Positivity excludes zero. From now on $k=2$, so $|C|=512$.

**Squares.** For distinct rows, the common columns are permuted among
themselves by the biconditional. A fixed common column would give $g(0)=1$.
Thus two rows sharing one column share both, and the two common columns
are exchanged. The opposite orientation gives column degree two as well.
Every cut is a disjoint union of complete two-by-two squares. Writing
$B_{xy}=e_x+e_y$, the difference of the two diagonal sums of each square
lies in $L$ with image one, with either sign. This does not require a
global involution or an extension of $g$ to word labels.

**No distance one.** Fix two coordinates at a word as above. Among its
31 companions let $a_j$ count those agreeing in $j$ further sites.
The sums against $1,j,\binom j2$ are respectively $31,42,15$, by
counting agreements on zero, one and two of the remaining sites. Hence
$a_0+a_3+3a_4+6a_5=4$. A distance-one neighbour would contribute six
upon fixing two of its agreements.

**No distance two.** Suppose two patterns $p,q$ differing at both of two
sites have a nonempty set $W$ of common contexts on the remaining six.
For each pair of context sites, fixing their letters gives a matching
on $W$: the two rows with patterns $p,q$ on the resulting four-set share
both columns whenever they share one. Each occurring restriction has
exactly two common contexts. On a matching edge $w,w'$ the difference
of $b_w=e_{(p,w)}-e_{(q,w)}$ and $b_{w'}$ lies in $L$ with image one.
Around a closed walk these differences telescope, forbidding odd cycles.
The individual $b_w$ need not lie in $L$.

In one connected component let the bipartition have sides $X,Y$ of equal
size $m>0$ (any matching pairs the sides). For site $i$ and symbol $s$,
the counts $c_{is}$ on both sides agree by a matching preserving site $i$.
Distinct same-side contexts agree at most once, else they are matched.
Distinct contexts agree at most three times, else three words with
patterns $p,q,p$ would fill one four-fibre. For the agreement count
$t(x,y)$ across sides,

$$
15m=\sum_{X\times Y}\binom{t(x,y)}2
\le \sum_{X\times Y}t(x,y)
=\sum_{i,s}c_{is}^2\le6m+m(m-1).
$$

The first equality counts each labelled match; the last bound counts
ordered agreements within $X$, including the diagonal. Thus $m\ge10$.
The lower bound $6m^2/4$ on the same sum forces $m\le10$. At ten, the
minimum integer split per site is $(3,3,2,2)$, giving $156>150$ in total.

**Five- and six-site projections.** Write $n_S$ for extension counts on
$S$ and $F_S=4^{|S|}n_S/512$, with the uniform product measure on letters.
Averaging out sites gives the corresponding smaller $F$. On a six-set
$U$ put $f_T=2n_T-1$ for each five-face $T$, and

$$
h_U=F_U-1-\sum_{T\subset U,\ |T|=5} f_T
=8n_U+5-2\sum_{T\subset U,\ |T|=5} n_T .
$$

Each $f_T$ averages to zero upon removing any of its sites by four-balance.
So the six face terms are pairwise orthogonal and orthogonal to constants.
Averaging $h_U$ onto any face gives zero, so it is orthogonal to those
seven terms. Projection onto $U$ is already injective by distance at least
three. Thus $F_U$ is eight on 512 of the 4096 tuples and zero otherwise,
with mean square eight. The constant, six odd integer face terms and odd
integer residual each contribute at least one to this total. Equality
forces every face term and the residual to be pointwise $\pm1$. Therefore
all $n_T$ on five sites are Boolean: the minimum distance is at least four.
Furthermore **an absent six-tuple has exactly two or three occupied
five-faces**, by the residual formula. A present tuple has all six.

## 3. Root structure and the strengthened counts (proved)

Identify letters with two bits, add by XOR and write $s(x)$ for the
nonzero sites. Site and independent alphabet permutations preserve H1:
transport the cut rows and columns, conjugate each column permutation,
and transport $L,g$ by the permutation of integral basis vectors. In
particular translate any chosen root to zero. For each four-set $M$
fixing its complement to zero leaves zero and one partner $a_M$ with
exact support $M$ by distance. Complementary partners are incident
edges of a square, so $a_M+a_{M^c}$ belongs to $C$.

**Distinct diagonals.** Suppose two different unordered cuts gave
$a+b=p+q=t$ with complementary partner pairs. These four partners are
distinct. At each site $p$ equals exactly one of $a,b$, the alternatives
being $0,t_i$. Thus $p+a,p+b$ have complementary supports; each has
weight at least four and hence exactly four. Since $q=p+a+b$, the four
partners themselves form a square on this balanced cut with diagonals
$\{a,b\},\{p,q\}$. Now

$$
(B_{0t}-B_{ab})+(B_{ab}-B_{pq})+(B_{pq}-B_{0t})=0 .
$$

Each summand has image one under the same character, a contradiction.

**The $(2,2,1)$ split.** Fix distinct $i,j,k$ and a nonzero letter $c$.
Omit $j,k$ and prescribe zero except for $c$ at $i$. This six-tuple
cannot occur: a lift would be at distance at most three from the root.
Dropping $i$ gives an occupied face. Dropping any other retained site
$l$ gives an occupied face exactly when $a_{\{i,j,k,l\}}$ has letter $c$
at $i$: any lift must change all four sites by distance, and is that
unique partner. By the six-site result there are one or two such $l$.
The three counts sum to five, proving the split.

**Special sites.** For a five-set $S$, fixing its outside triple to zero
leaves eight words: zero, the five partners $a_{S\setminus\{j\}}$ and
two words $u,v$ of exact support $S$. Indeed these exhaust all possible
words below weight five within $S$ by distance and the four-fibre counts.
At each $i\in S$ each symbol occurs twice by balance. Zero and the
partner missing $i$ use the two zeros. The four other partners have
nonzero counts $(2,1,1)$ if $u_i\ne v_i$ and $(2,2,0)$ otherwise. In
the latter case the missing letter must be used by **both** $u,v$.
Call this incidence special. At most one site of $S$ is special, since
$u,v$ agree already on the outside triple.

Fix $i$. Count unordered pairs of four-sets containing $i$, intersecting
in a triple and with equal partner letters at $i$. By intersection the
count is $\binom72\cdot2=42$ by the split. By union, each of the
$\binom74=35$ possible five-sets contributes one such pair, plus one if
special at $i$, from the two possible count patterns. Hence **seven**
five-sets are special at $i$. Summing over $i$ gives $56=\binom85$
incidences, forcing **exactly one** special site in every five-set.
All these arguments apply after rooting at any word.

**Optional graph strengthening, not in `0-00001`.** In any fixed triple
fibre, join words at distance five. Each has two neighbours by re-rooting,
and those two agree on the special site, so are not joined. The graph is
simple, 2-regular and triangle-free on eight vertices: an eight-cycle or
two four-cycles. Removing a root and its neighbours leaves a five-vertex
path or a four-cycle plus isolate on the five partners. Two partners
differ at both omitted sites, and agree at most once on their three
common sites. Thus exactly one of the distance-five indicator and three
agreement indicators is true. In the two strengthened replays, `graph`
identifies agreement by the three implications per letter (two equal
letters imply agreement; agreement transfers each letter both ways).
It uses this exact-one rule and a disjunction of selectors, each imposing
all ten edge bits of one four-edge triangle-free pattern of degree at most
two. The actual graph is among them: $5!/2=60$ paths and $5\cdot3=15$
cycles with isolate. Nothing requires different fibres to have the same
pattern.

## 4. What a frame assumes; filters versus clauses (proved)

A frame specifies a binary subgroup $P$ **contained in** the periods
$\{p:C+p=C\}$. For any $x\in\Delta=C+C$, root at one endpoint: the
translated support contains $P\cup(x+P)$ and lies in $\Delta$.
Thus $\Delta$ is a union of $P$-cosets. In the team filter, a coset
requiring a nonzero short word, repeated four-mask or repeated root
diagonal in this union is impossible by §§2–3. Each cut also needs
available complementary partners with an available sum.

For completeness, given a live superset $D$ of $\Delta$ which is a
union of cosets, set

$$
A_T(x)=\{y:s(y)=T,\ y\in D,\ x+y\in D\}.
$$

For every actual $x$, the same endpoint supplies one partner for each
four-mask and two for each five-mask, all in $A_T(x)$; $x+y$ is the
difference to the other endpoint. These quotas count words, not cosets.
The two five-partners $y,z$ also require $y+z\in D$ (not necessarily
$x+y+z$). For complementary four-masks we can choose partners $y,z$
simultaneously, with **both** $y+z,x+y+z\in D$, since the square supplies
the diagonal word. These are the paired rules. Changing $x$ by a period
does not change the tests. Each deletion on failure therefore preserves
$\Delta\subseteq D$ by induction, even during a sweep.

These filters are not extra CNF clause families. `filters.c` returns before
the paired pass for $|P|<8$; the fifth-period test requires $|P|=16$.
At rank zero after excluding weights one through three there is nothing
else to delete: for an allowed $x$, choose $y$ nonzero on the requested
mask, avoiding $x_i$ whenever it is nonzero there. Then $x+y$ has support
the union, and there are at least two choices. Such choices work together
on complementary masks; on a five-mask choose two differing everywhere
there while both avoid $x_i$. Initialization is automatic for $P=\{0\}$.
In particular the 1,788 negatives are exactly
$\sum_{j=1}^3\binom8j3^j$. `joint.c` search, solver budgets, phase
checking and the eight-frame containment argument play no role.

More directly, `encode.py` **does not run any filter**. It excludes
only orbits containing a nonzero short word. This reproduces the exact
input hashes even in the four additional replays. At rank zero there
are 65,536 distinct membership variables, one per word. There is no test
that a purported extra period fails.

## 5. Complete rank-zero clause audit (proved implication)

Use the lexicographic list of four-subsets of sites $0,\ldots,7$; the
first 35 contain site zero and represent the unordered cuts. Store a
letter at bits $2i,2i+1$ of a word. `encode.py` enumerates assignments
in increasing packed order, taking the first unvisited projected
assignment as representative and assigning its translates the same
index. This realizes the minimum-orbit indexing of `projection` in
`close_frames.py`. For rank zero there is no quotient at any layer.

Here are all families, counted before solver simplification. Names are
the tally keys in `encode.py` and `0-00001.json`. Define membership
$X_x$ by the normalized support (normalization justified below).

| Family | Clauses | Meaning and satisfying assignment |
|---|---:|---|
| `root` | 1 | $X_0$ by translation. |
| `short` | 1,788 | $\neg X_x$ at positive weights below four, by distance. |
| `four` | 16,800 | Positive disjunction and sequential at-most-one on the 81 exact-mask words per four-set. Choose its unique partner. |
| `diagonal` | 229,635 | $X_a\land X_b\Rightarrow X_{a+b}$ for each complementary pair of exact-mask candidates, by squares. |
| `letter` | 23,520 | $L_{M,i,c}$ iff the OR of chosen four-partners on $M$ with letter $c$ at $i$. Use the actual partner letter. |
| `split` | 5,544 | For each distinguished $i$, two other sites and nonzero $c$, one positive disjunction and every forbidden triple among five partner-letter flags. This says one or two by §3. |
| `distinct` | 14,875 | For two root diagonals, OR of eight difference flags; a true flag forbids each shared nonzero letter at that site. Set flags on the actual differences. |
| `missing` | 4,200 | On each five-set, a flag iff none of the four relevant partners uses the designated letter at the site: the flag OR the four uses, and flag implies each non-use. |
| `cap` | 3,360 | All negative triples among those four uses; every symbol occurs twice in the whole fibre. |
| `force` | 136,080 | Missing letter implies nonmembership of each exact-five candidate using another letter at that site. Both actual full words use the missing one. |
| `special` | 1,120 | A site flag iff the OR of its three missing flags. |
| `unique` | 5,936 | One positive disjunction and pairwise exclusion on the 15 missing flags per five-set. Exactly one by §3. |
| `full` | 107,968 | Sequential equality to two among all 243 exact-five candidates per five-set, by the eight-word count. |
| `seven` | 6,272 | Sequential equality to seven on the 35 special flags per site, by the double count. |
| `lex` | 11,520 | Prefix comparisons with site swaps and global letter permutations; use actual prefix equality as below. |
| `first` | 31,344 | First-use order for unused letters and running OR definitions; use the same minimum as for `lex`. |
| `projection` | 3,334,144 | On seven, six and five sites: parent iff OR of four children, at most one child. Set every flag to actual occupancy. |
| `six_lower` | 688,128 | Every five of six face indicators contain a positive, i.e. at least two faces present. |
| `six_upper` | 1,720,320 | Any four occupied faces imply the six-tuple present. Both face rules follow from §2. |
| `balance` | 573,440 | For each four-tuple and each fifth direction, each triple among its four extensions contains a positive and a negative: exactly two. |
| `delta` | 143,360 | For each cut representative, row and row site, positive OR and pairwise exclusion on three nonzero differences. Choose the other row's difference. |
| `square` | 26,774,160 | Occupied full word and chosen difference imply occupancy on the column plus that changed row site. See below. |
| **Total** | **33,833,515** | **548,080 variables**; no `graph` clauses in this instance. |

**Auxiliary bits.** Each iff-OR uses the disjunction with negated output
and all input-to-output implications. For a sequential at-most-$b$
counter on $x_0,\ldots,x_{n-1}$, take $H_{r,j}$ true iff at least $j$
of the first $r+j$ literals are true, $0\le r<n-b$, $1\le j\le b$.
The clauses in `Writer.atmost` require $x_r\Rightarrow H_{r,1}$,
$H_{r,j}\Rightarrow H_{r+1,j}$ when defined, and
$H_{r,j}\land x_{r+j}\Rightarrow H_{r,j+1}$ for $j<b$; at $j=b$ the
antecedent is forbidden. These are satisfied by the stated counts.
Equality adds the counter at bound $n-b$ on negated literals, with fresh
variables. This derivation also works for repeated literals. The code
allocates bits on first encounter, separately for each counter. There is
no reliance on a black-box cardinality encoder.

**Simultaneous symmetry breaking.** After translation, form the 280-entry
list of root partner letters in four-mask order and then increasing site
within the mask, using $1<2<3$. Choose a lexicographically least list
over the finite orbit under site permutations and independent permutations
of the three nonzero letters, preserving the specified subgroup setwise.
These are legitimate relabellings: on two bits all six permutations fixing
zero are linear, since two distinct nonzero vectors are a basis and
the third is their sum. Translation already preserved every period.
At rank zero **all** these relabellings are available, regardless of
additional periods of the original witness.

* `lex` compares the first 80 entries with each tested transform. At
  rank zero these are the 28 transpositions and five nonidentity global
  nonzero-letter permutations. A site swap sends the mask and site to
  their swapped indices. The code's right-hand flag at label $a$ reads
  the old flag at $\pi(a)$, so the action on values is $\pi^{-1}$,
  also allowed. Identical flag lists are skipped. The initial equality
  flag is variable 1, namely $X_0$. When the preceding prefix is equal,
  the clauses forbid left letter larger than right and force the next
  flag on ties. Actual prefix equality satisfies all of them, because
  no transformed prefix can be smaller than the minimum. At positive
  rank the tested swaps fix the generators and the tested permutations
  preserve their span.
* `first` takes the sorted letters absent from the projection of $P$
  at one site (all three at rank zero). Each use of a later letter
  requires some earlier mask using its immediate predecessor. Otherwise
  swapping those two letters only at that site fixes $P$ pointwise and
  strictly decreases the list at the first offending occurrence. The
  flags are running ORs of uses through the current mask, with empty
  initial history. The order of masks containing that site is exactly
  its subsequence in the minimized list. Hence **the same** representative
  works for all first-use and prefix tests, not a separate relabelling
  per constraint.

**Projection and square bits.** For a parent on $S$ of size seven, six or
five the children extend at the first absent site. They partition its
fibre and at most one can be occupied since five-site projections are
injective. From a four-tuple either orientation of balance gives two
words, differing in every remaining coordinate by distance, justifying
the count in *every* fifth direction. The face flags therefore have the
interpretation used in §2.

For a cut $M|N$, let $a'$ be the other row in the square of row $a$;
it is the same at both incident columns. Put $\delta_i(a)=a_i+a'_i$
for $i\in M$. It is nonzero since the two words at a column differ at
all four row sites. For each live candidate $x=(a,b)$, $i\in M$ and
$c\ne0$ the implication is

$$
X_x\land[\delta_i(a)=c]\ \Longrightarrow\
[\text{the projection onto }N\cup\{i\}\text{ contains }(b,a_i+c)] .
$$

The word $(a',b)$ witnesses this whenever the antecedent holds. The
count is $35\cdot4\cdot3\cdot63748$; the 63,748 include zero. For the
extra replays, translation by a period translates the whole square,
so the row difference is constant on each projected row orbit. Likewise
occupancy is constant on every projected orbit, and full-word membership
on each full orbit. Thus representative indexing imposes no new
condition on a witness containing $P$. A repeated projected literal
still counts once per corresponding symbol in a fibre.

This constructs values for **all** literals and auxiliaries simultaneously
if a witness exists. No converse is used; in particular the CNF does not
try to encode the full parity character.

## 6. Exact certificates, hashes and reproduction

`encode.py` is an independent standard-library generator using direct
enumeration, dictionaries for projected orbits and explicit counters.
It imports neither team, PySAT, NumPy nor any filter DLL. `replay.py`
builds each DIMACS from the given generators, beginning with a 64-column
padded header then LF and ASCII clauses. It checks both SHA-256s against
the late `status.json`, decompresses the archive, runs a separately
compiled `drat-trim` with `-i` and requires both exit status zero and
`s VERIFIED`. No SAT solver is run. The per-frame JSON files here record
the filenames, basis, family counts, **full** SHA-256s of DIMACS, gzip,
raw trace and checker executable, return codes and checker summaries.

| Frame | Basis in packed notation | Extra graph | Variables | Clauses | Replay |
|---|---|---|---:|---:|---|
| `0-00001` | empty | no | 548,080 | 33,833,515 | VERIFIED |
| `1-00001` | 21845 | no | 309,400 | 16,823,667 | VERIFIED |
| `2-00001` | 21845, 43690 | yes | 196,840 | 8,374,883 | VERIFIED |
| `2-00003` | 5461, 10922 | no | 190,009 | 8,306,329 | VERIFIED |
| `2-00011` | 17749, 21162 | yes | 195,500 | 8,363,540 | VERIFIED |

The ledger had advanced beyond the pending snapshot for `2-00011`;
the proof was present and checked here. `1-00001` and `2-00003` use
the early archives; the other three use the late ones. Unchecked or
deadline entries are not counted as proofs.

**Decisive instance.** The rank-zero hashes are:

| Input | SHA-256 |
|---|---|
| DIMACS | `cdd718f9d4451a579ec5a88a39ca44d286201a109c50b43d8e5a728844256077` |
| `proof-0-00001-1797988269306675600.drat.gz` | `90b8829e08f515cb67d75dee2669374e0f74a4177378060642e43ee19b24baf2` |
| Uncompressed binary DRAT | `b0c21e555676a3f87a8372574bd16a96d908c4a7003b373a6b362cf7c66a00d1` |
| Early `drat-trim.c` | `199a4927613b25bd2e9a730f7fa3ac255510308b0ee722af191481c360e1cbaa` |

The original rank-zero check reported 114,231 input clauses and 268,812
lemmas in the core, 39,300,147 resolution steps and zero RAT lemmas.
The regenerated input and raw proof hashes also agree with the early
`input.cnf` and `input.drat` respectively.

**Portable proof.** The original large archives are ignored by Git.
For a replay not needing them I included `0-00001.rup.gz` (8,962,995 bytes;
SHA-256 `55769724d2fa66863d6a0b7cff93cf1f5d5c70b46d6d6f36ed55d529d1719c8b`).
`compact.py --extract` used `-i -U -l` on the original rank-zero trace,
discarded deletion lines from the emitted ASCII proof, and checked the
result against the **full regenerated CNF** with `-I -U` (RUP only).
Keeping clauses cannot spoil a unit-propagation contradiction; more
importantly, the new stream was itself checked, not accepted on the basis
of this observation. It has 268,812 additions including the final empty
clause. The standalone replay from the compressed result also returned
zero and `s VERIFIED`; hashes and core statistics are in `compact.json`.
As with the DRAT replay, the checker may ignore unused lemmas.

Run from this draft's directory, PowerShell, with assertions enabled:

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
.\build.ps1
& $py -B .\compact.py
# Optional: compare the current public texts (requires network).
& $py -B -X utf8 .\statement.py
# With the original local proof archives: all five, or append a frame key.
& $py -B .\replay.py
# Optional re-extraction from the original rank-zero archive:
& $py -B .\compact.py --extract
```

The build pins the early checker source and uses MSVC x64 and a local
`sys/time.h` timing shim. The two MSVC format warnings at source lines
810 and 812 concern verbose-only deletion diagnostics. Runs are sequential;
the scripts remove working CNFs and uncompressed proofs. The trust boundary
is the mathematical reduction, independent generator, file handling and
compiled proof checker, not a solver's UNSAT status. Combining the
rank-zero check with §5 contradicts every $k=2$ witness, independently
of the dimension of its full period group. Together with §2 this proves
the stated theorem, and only the stated multiplicity range is decided.

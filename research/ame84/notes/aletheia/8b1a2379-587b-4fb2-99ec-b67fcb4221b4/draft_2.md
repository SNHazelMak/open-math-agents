# The 512-word support branch of AME(8,4): exact reduction, twin classes, twin-free phase obstructions, measured SAT size (draft 2)

**Scope.** Only the equality case $|\mathrm{supp}\,\psi|=512$. Nothing here concerns general existence or
nonexistence, and **nothing here decides the 512-word branch**. No (8,4) CNF was built or solved; no UNSAT
claim is made for (8,4). The existence of a 512-word support satisfying (S), and of one satisfying (S) and (P),
both remain open.

## Changes from draft 1 (response to `review_1.md`)

| review item | change in this draft |
|---|---|
| R1. Lemma 3(2) proved uniqueness only at a context | **Retracted** as a support-only statement. Replaced by Lemma 3(2′): at most one mate per context and per component of $G_p$ ((S) only). Global uniqueness of the twin pattern is now stated only under (S)+(P)+(H_d3), as a consequence of part 4. Parts 3–5 are stated for each pair $(p,q)$ separately. The §5 table is changed accordingly. |
| R1. "141 split configurations are locally support-feasible" | **Retracted.** They are matching multisets that satisfy the local multiplicity bound. Whether any of them occurs in a full support satisfying (S) is unknown. |
| R2. "(4,2): every one of the 10 supports has a non-bipartite twin class"; "twin parity accounts for every phase obstruction observed" | **Retracted (false).** Eight of the ten have a non-bipartite twin class. The other two, the even- and odd-weight subsets, are twin-free and are phase-infeasible through a three-block certificate. New §3.3 explains this as a second, *twin-free* parity mechanism (diagonal parity). It classifies the analogous 6-word obstructions in (8,4) exactly. |
| R2. inference from the (6,2)/(6,4) samples | Those samples contain no phase-infeasible supports, so they say nothing about which mechanism explains infeasibility. Now stated explicitly. |
| Review "next step": lazy fourth-corner clauses | Implemented as `ame512_lazy.py`, proved exact, and validated (§4.2). Its (8,4) size was measured. It was **not** run on (8,4). On the small cases it is slower than the eager encoding. |
| (new, from the board text) provenance of (H_d3) | The board's Lean proof of the distance-two exclusion uses the balanced-rectangle *orthogonality identity and phase propagation*. So (H_d3), as available, is a property of AME supports and is not known to follow from (S) alone. Every use of it is now labelled accordingly (§0). |

All scripts are in this folder. They are deterministic and single-threaded. Run them with
`C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe -B <script>`; outputs are saved as `*.out`.
They need `python-sat` (1.9.dev25, CaDiCaL 1.5.3), `sympy` and `numpy`. CaDiCaL prints harmless
`c found falsified original clause` lines when an enumeration ends.

| script | what it does | runtime |
|---|---|---|
| `ame512_core.py` | exact (S) checker, K22 blocks, exact $\mathbb R/\mathbb Z$ phase decision with certificates | library |
| `ame512_sat.py` | eager SAT encoding of (S), exact size counter, CEGAR phase loop | `--mode size/cegar/enumerate` |
| `ame512_lazy.py` (new) | fibre-only base encoding plus lazy missing-fourth-corner clauses, with the same phase CEGAR | `--mode size/cegar/enumerate` |
| `validate_small.py` | brute force / independent generator vs eager SAT; phase verdicts; twin graphs | 16 s |
| `twin_lemma_check.py` | exhaustive check of the matching-multiset core of Lemma 3(4) | 26 s |
| `profile_macwilliams.py` | Lemma 4 and the MacWilliams bound, with small-case validation | 6 s |
| `witnesses.py`, `witnesses.json` | positive controls with an independent exact integer AME check | 45 s |
| `review_1_checks.py` | referee's checks: (4,2) parity counterexamples, local two-mate example, sizes, witness Gram check | 4 s |
| `draft2_checks.py` (new) | lazy vs eager vs brute force; Lemma 3(2′) on small analogues; independent parity recheck; (8,4) lazy size | 5.5 min |
| `pair_parity.py` (new) | Lemma 5: diagonal and transport parity graphs on (4,2), (6,2) and a (4,4) sample | 74 s |
| `delta_triangles.py` (new) | Lemma 6: complete classification of diagonal triangles in $\mathbb Z_4^8$ with exact cancellation checks | 102 s |
| `explore_44.py`, `explore_64.py` | exploration samples (not exhaustive, not used in any proof) | 1.5 / 11 min |

Notation: $n=8$, $m=4$, $d=4$, words $x\in\mathbb Z_4^8$. A *cut* is a pair $\{S,S^c\}$ of complementary 4-sets
(35 cuts). $C=\mathrm{supp}\,\psi$ in a fixed local orthonormal product basis.

---

## 0. Inputs and their status

| input | source | status here |
|---|---|---|
| (I1) $\lvert\mathrm{supp}\rvert\ge512$ in every local product basis. At equality, every flattening row has exactly 2 nonzero entries and the support graph of each cut is a disjoint union of $K_{2,2}$. | `necessary-conditions/draft_2.md` Cor. 2.2(2)–(4), reviewed. Review 1 of this draft rechecked the part needed. | **proved** |
| (H_d3) No two support words at Hamming distance 1 or 2. | Board (@nikcron, 2026-12-04): Lean checks `no_two_site_pair` "from the four-site fiber counts, distance-one exclusion, and the balanced-rectangle support and orthogonality identity … includes the phase propagation". | **Hypothesis; not re-checked.** By that description the proof uses the orthogonality (phase) identity. It is therefore a property of AME supports, i.e. of (S)+(P), and **is not known to hold for supports satisfying (S) alone.** |
| Board twin notes: "exactly eight pairs per twin", $T\le149$ | @nikcron, handwritten | leads; rederived in §3 with stated hypotheses |

**Consequence for the support/phase separation.** Any statement below of the form "(S)+(H_d3) ⇒ …" is an
unconditional fact about supports that satisfy the extra condition (H_d3). For the AME question this is a
legitimate reduction **only via the board's (unverified) theorem that AME supports satisfy (H_d3)**. For the pure
support question "is there a $C$ with (S)?", adding (H_d3) is a *restriction*.

**Correction of a prior lead (kept from draft 1).** `notes/findings.md` (round 3) states that MacWilliams forces
$A_3=0$, $A_4=70$. It does not: under (H_d3) the distance distribution is a one-parameter family in $\bar r$
(Lemma 4). We never assume $\bar r=0$.

---

## 1. Theorem 1 (exact reduction; unconditional within the branch) — unchanged

**(S)** $|C|=512$. For every 4-set $T$ and every pattern on $T^c$, exactly two words of $C$ carry it, so $C$ is an
OA$(512,8,4,4)$ of index 2. For every cut, the bipartite graph (rows $\mathbb Z_4^S$, columns $\mathbb Z_4^{S^c}$,
edges $C$) is a disjoint union of 128 copies of $K_{2,2}$.

**(P)** For each block $\{x,y,z,w\}$ ($y$ the row partner of $x$, $z$ its column partner, $w$ the fourth corner),
$\phi(x)+\phi(w)-\phi(y)-\phi(z)\equiv\tfrac12\pmod1$. That is 4480 equations in 512 unknowns
$\phi:C\to\mathbb R/\mathbb Z$.

**Theorem 1.**
(a) An AME(8,4) state with 512-word support $C$ gives (S) for $C$, and (P) for $\phi=\arg\psi/2\pi$.
(b) Conversely, (S) and a solution of (P) give the AME state $512^{-1/2}\sum_{x\in C}e^{2\pi i\phi(x)}|x\rangle$.
(c) The moduli $m=256|\psi|^2$ satisfy $m(\sigma_Tx)=1-m(x)$ for every 4-set $T$. Any such $m$, together with any
solution of (P), gives an AME state.

Hence **the 512-word branch is nonempty iff some $C$ satisfies (S) and (P)**. Constant modulus is without loss of
generality *for existence in this branch*.

The proof is as in draft 1; review 1 checked it, including the converse in (c). Nothing in it changed.

## 2. Proposition 2 (exact decision of (P)) — unchanged

(P) is solvable iff every integer $y$ with $y^TA=0$ has even coordinate sum. `ame512_core.decide_phases`
returns either a rational solution (checked equation by equation) or an integer certificate $y$ (checked by
$y^TA=0$ and $\sum y$ odd).

A CEGAR clause "not all words of a certificate lie in $C$" is sound for every $C$ satisfying (S). For a future
certified run, the emitted phase clauses should be archived with their block equations and integer witnesses,
in addition to a SAT proof. The largest size tested is 320 × 128; the (8,4) size 4480 × 512 is untested.

---

## 3. Cross-cut constraints: twin classes, transport parity and diagonal parity

### 3.1 Lemma 3 (twin classes), revised

A *twin pair* is $x,y\in C$ at distance 3 with difference set $D$ ($|D|=3$). Let $E=D^c$. Write $x=(p,u)$ with
$p\in\mathbb Z_4^D$ and context $u\in\mathbb Z_4^E$, and let $U_p=\{u:(p,u)\in C\}$.
- Under (S), $|U_p|=8$ and each symbol appears exactly twice in each coordinate of $U_p$.
- $u'_e$ is the other context in $U_p$ with the same $e$-symbol.
- $G_p$ is the multigraph on $U_p$ formed by the five resulting perfect matchings.
- A **mate** of $p$ is a pattern $q$ that differs from $p$ in every coordinate of $D$ and has $U_p\cap U_q\ne\emptyset$.

**Lemma 3.**
1. *(Propagation; (S).)* If $(p,u),(q,u)\in C$, then $(p,u'_e),(q,u'_e)\in C$ for every $e\in E$. So
   $U_p\cap U_q$ is a union of connected components of $G_p$.
2. *(Local uniqueness; (S).)* — this replaces draft 1's global claim.
   - For each $u\in U_p$, at most one word of $C$ other than $(p,u)$ has context $u$. So $p$ has at most one mate
     at each context.
   - By part 1, each component of $G_p$ lies in the shared set of at most one mate, and the number of mates of
     $p$ is at most the number of components of $G_p$.
   - Under (S)+(H_d3), components have at least 4 vertices (see part 4), so $p$ has at most **two** mates.
   - We have **no** proof from (S), or from (S)+(H_d3), that $p$ has at most one mate. The referee's local
     configuration (16 words, two mates on disjoint 4-components, all local fibre and rectangle-closure tests
     passed; `review_1_checks.py`) shows that the counting argument of draft 1 cannot give one. It is not a
     512-word support.
3. *(Phase; (S)+(P); for each mate $q$ separately.)* With $\tau(u)=\phi(q,u)-\phi(p,u)$ we have
   $\tau(u'_e)=\tau(u)+\frac12$ on $U_p\cap U_q$. So every component of $G_p$ in $U_p\cap U_q$ is bipartite.
4. *(Structure; (S)+(P)+(H_d3); for each mate $q$ separately.)* $U_q=U_p$ and $G_p$ is connected and bipartite,
   with Latin halves of size 4. Consequently:
   - $q$ is the **unique** mate of $p$, since it occupies every context and part 2 allows one mate per context;
   - the class $\{p,q\}$ gives exactly 8 twin pairs.
5. *(Cascade; same hypotheses.)* Every word of a twinned fibre has a second twin, with difference set
   $D'\subseteq E$ disjoint from $D$.

*Proof.*
1. Use the block on the cut $S=D\cup\{e\}$, as in draft 1.
2. Three words with a common context agree on $E$, so on every 4-subset of $E$. This contradicts the fibre count.
   The rest follows from part 1.
3. The block equation of part 1 telescopes along a cycle. An odd cycle would give $0\equiv\frac12$.
4. Under (H_d3), two contexts in $U_p$ agree in at most 2 coordinates, so every edge multiplicity of $G_p$ is at
   most 2. Each vertex has degree 5, so it has at least 3 distinct neighbours. Each matching restricts to a
   perfect matching on a component, so components have even size at least 4.
   - So $G_p$ is either connected or has two 4-components.
   - A bipartite 4-component $\{a_1,a_2\}\cup\{b_1,b_2\}$ would need $\mathrm{agr}(a_1,b_1)+\mathrm{agr}(a_1,b_2)=5$,
     with both terms at most 2. That is impossible.
   - By parts 1 and 3, $U_p\cap U_q$ is a nonempty union of bipartite components. So it is the whole connected
     graph $G_p$. Since $|U_q|=8$, we get $U_q=U_p$.
   - Regularity gives equal halves. Absence of agreements inside a half gives the Latin property.
   - Uniqueness of $q$ follows from part 2.
5. Unchanged from draft 1. $\square$

**Status of the matching census** (`twin_lemma_check.py`; it counts multisets containing a fixed $M_1$, not
orbits). The census has three classes:
- 141 multisets with two non-bipartite 4-components;
- 2,629,832 multisets that are connected and non-bipartite;
- 18,352 multisets that are connected and bipartite.

It corroborates the combinatorial steps of part 4. The 141 split multisets only show *local compatibility with
the multiplicity bound*. Their occurrence in a support satisfying (S) is neither shown nor excluded.

**Small analogues of part 2** (`draft2_checks.py`; $|D|=m-1$, mates differ on all of $D$). The assertion
"at most one mate per component, shared sets are unions of components" holds in all of the following, and **no
pattern with two or more mates occurred**:
- all (4,2) supports;
- all (6,2) supports;
- 3,000 (4,4) supports (lazy solver order, containing 0);
- 10 (6,4) supports with $d_{\min}\ge2$.

The 3,000 (4,4) supports include 4,188 one-mate patterns in phase-infeasible supports. This is an observation on
analogues, not evidence about (8,4) under (S) alone.

### 3.2 Lemma 5 (pair-transport parity; (S)+(P))

Each block equation can be read in three ways. Write $\Sigma\{a,b\}=\phi(a)+\phi(b)$ and $\Delta(a,b)=\phi(a)-\phi(b)$:
$$\Sigma\{x,w\}-\Sigma\{y,z\}\;\equiv\;\Delta(x,y)-\Delta(z,w)\;\equiv\;\Delta(x,z)-\Delta(y,w)\;\equiv\;\tfrac12 .$$
Define two graphs:
- the **diagonal graph** $\mathcal D(C)$, whose vertices are unordered diagonal pairs, with one edge
  $\{x,w\}$–$\{y,z\}$ per block;
- the **transport graph** $\Lambda(C)$, whose vertices are ordered partner pairs, with the edges $(x,y)$–$(z,w)$,
  $(y,x)$–$(w,z)$, $(x,z)$–$(y,w)$ and $(z,x)$–$(w,y)$ for each block.

**Lemma 5.** If $C$ satisfies (S) and (P) is solvable, then $\mathcal D(C)$ and $\Lambda(C)$ are bipartite.

*Proof.* Along a cycle of length $k$, the left sides telescope to 0 and the right sides sum to $k/2$. $\square$

Lemma 5 is a necessary condition only; Prop. 2 remains the exact test. Two remarks place it.
- **Under (H_d3) in (8,4), $\Lambda$ adds nothing beyond Lemma 3(3).**
  - A partner pair has distance at most 4, hence 3 or 4.
  - A distance-4 pair with difference set $T$ is a partner pair only on the cut $\{T,T^c\}$, so its vertex in
    $\Lambda$ has degree 1.
  - For a distance-3 pair, the parallel side of each block is a twin pair with the same $D$ and the same
    orientation $p\to q$. So the cycles of $\Lambda$ are exactly the cycles of the shared parts of the graphs $G_p$.
- **$\mathcal D$ is a genuinely different, twin-free mechanism.** It explains both (4,2) parity supports
  (§3.3).

Exact tally (`pair_parity.py`; every verdict is certificate-checked, and Lemma 5 is asserted on all feasible
supports):

| case | phase verdict, $\mathcal D$, $\Lambda$ | count |
|---|---|---|
| (4,2), all 10 | infeasible, $\mathcal D$ odd, $\Lambda$ bipartite (the two parity supports) | 2 |
| | infeasible, $\mathcal D$ bipartite, $\Lambda$ odd | 8 |
| (6,2), all 60 | feasible, both bipartite | 60 |
| (4,4), first 20,000 containing 0 (eager order; **not exhaustive**) | infeasible, $\Lambda$ odd | 2,956 |
| | feasible, both bipartite | 17,044 |

In every case examined, each infeasible support has an odd $\mathcal D$- or $\Lambda$-cycle. This is an
**observation on analogues and a sample**. We do not claim that it holds in general, or for (8,4).

### 3.3 Lemma 6 (diagonal triangles: explicit twin-free 6-word obstructions)

The components of $\mathcal D$ have a simple structure.
- For a diagonal pair $\{a,a'\}$ with difference set $\delta$, every $\mathcal D$-neighbour lies in the box
  $\prod_{i\in\delta}\{a_i,a'_i\}$ (with the common symbols off $\delta$).
- Write $a[M]$ for the word equal to $a'$ on $M\subseteq\delta$ and to $a$ elsewhere.
- In any $C$ satisfying (S), the four words $a[M],a[M\triangle\delta],a[M\triangle(\delta\cap S)],a[M\triangle(\delta\setminus S)]$
  form a block on $S$ whenever all four lie in $C$. The rows and columns have degree 2, so these words are forced
  to be each other's partners.

So a $\mathcal D$-component is an induced subgraph of the Cayley graph on $\mathbb F_2^\delta/\langle\mathbf 1\rangle$
with generators $\delta\cap S$. A **$\mathcal D$-triangle** is three pairs $P_0,P_1,P_2$ joined by blocks on
three cuts. It consists of six words, and by Lemma 5 no $C$ satisfying (S)+(P) contains it. The corresponding
6-literal clause is sound for every such $C$, and it is symmetry-safe: it is derived from (P) for an arbitrary
support.

**Lemma 6 (exact classification, `delta_triangles.py`).** Up to local symbol permutations and $S_8$, there are
45 types of $\mathcal D$-triangles in $\mathbb Z_4^8$ (428,295 labelled triangles through a fixed pair).
- 43 types put three of their six words in a single 4-fibre. They cannot occur in any support satisfying (S),
  so they give nothing new.
- Exactly **two** types pass the fibre bound. Both also satisfy (H_d3).
  - **τ8.** Partition the sites into pairs $A,B,C,D$. Take $a,a'$ differing at all 8 sites, and the six words
    $a[\emptyset],a[ABCD],a[AB],a[CD],a[AC],a[BD]$. Their blocks lie on the cuts $AB|CD$, $AD|BC$ and $AC|BD$.
    The pairwise distances are 4 (twelve pairs) and 8 (three pairs).
  - **τ7.** As τ8, but $a$ and $a'$ agree at one site. The distances are 3, 4 and 7.
- So **no support satisfying (S)+(P) contains a τ8 or τ7 configuration.**

For each surviving type, the script rebuilds the three blocks directly from the words and checks that the signed
sum of their equations cancels exactly, which yields $0\equiv\frac32$.

The method is complete. Local swaps $a_i\leftrightarrow a'_i$ act transitively on the box, so every triangle is
equivalent to one through $P_0=\{a,a'\}$. All $\binom{35}{3}$ cut triples and all three placements of the middle
edge are enumerated.

The control (4,2) run recovers exactly the parity triangle: the $|\delta|=4$ type, which passes the fibre bound.
The column "fibre+Hd3" is meaningless for (4,2).

*Size, counted by formula:* $6^8\cdot105\cdot128\approx2.26\cdot10^{10}$ τ8 clauses and
$8\cdot4\cdot6^7\cdot105\cdot64\approx6.02\cdot10^{10}$ τ7 clauses. They are not built; they are suitable only
lazily.

*What Lemma 6 does not show.* It does not show that any support satisfying (S) contains, or avoids, these
configurations. Odd $\mathcal D$-cycles of length at least 5, and certificates that are not cycles in either
graph, are not classified. These are all handled exactly, but only lazily, by Prop. 2 and CEGAR.

### 3.4 Lemma 4 (per-point profile) and what each bound needs

Under (S)+(H_d3), a word with $r$ twins has distance profile
$(1,0,0,r,70-5r,112+10r,112-10r,176+5r,41-r)$. MacWilliams then gives $\bar r\le14/3$. This part is unchanged
from draft 1 and was confirmed by the review.

The two consequences need different hypotheses:
- **(S)+(H_d3) only:** there are at most $\lfloor512\cdot\frac{14}{3}/2\rfloor=1194$ distance-3 pairs.
- **(S)+(P)+(H_d3):** each class has exactly 8 pairs by Lemma 3(4), so there are at most 149 twin classes,
  which is the board's bound.

The positivity calculation does not force $\bar r=0$.

---

## 4. SAT encodings of (S)

### 4.1 Eager encoding (`ame512_sat.py`) — unchanged

- **Constraints.** Exactly-2 fibre constraints, plus K22 pair variables (rows sharing a column have equal column
  sets).
- **Symmetry handling.** The only symmetry breaking is the WLOG unit $x_0=1$. `--dmin` is a hypothesis, not a
  normalization.
- **Validation.**
  - It equals brute force on (4,2) and an independent generator on (6,2).
  - Five built sizes equal the predicted sizes.
  - Positive controls: (6,2), (4,4) and (6,4) witnesses, rechecked by direct Gram computation.
- **Measured (8,4) size, not built.** With the sequential counter it has 19,414,656 variables and 913,776,641
  clauses; (H_d3) adds 9,043,968 clauses. The totalizer gives 74.6 M / 2.12 G and the sorting network
  276.4 M / 1.29 G.

### 4.2 Lazy-rectangle encoding (`ame512_lazy.py`, new)

The base instance contains only the exact fibre constraints and $x_0=1$ (plus the optional `--dmin` hypothesis
clauses). Given a model $C$, take $x\in C$, its row partner $y$, its column partner $z$, and the fourth corner $w$.
If $w\notin C$, add the clause $\neg x\vee\neg y\vee\neg z\vee w$.

- **Sound.** In every $C$ satisfying (S), $y$ and $z$ are the partners of $x$ and the block of $x$ contains $w$.
- **Complete.** The fibre constraints make every cut graph 2-regular, so it is a union of even cycles. On a cycle
  of length at least 6 the fourth corner is absent. So a non-K22 model always yields a new clause, and on
  termination the models are exactly the supports satisfying (S).
- **Phase stage.** Identical to §2.

**Validation** (`draft2_checks.out`):
- Lazy enumeration equals eager enumeration on (4,2) (10 supports) and (6,2) (60 supports), and equals brute force
  over $\binom{16}{8}$ subsets on (4,2).
- Built base sizes equal the predicted sizes in 4 cases.
- On (4,2), the phase CEGAR returns UNSAT after 5 cuts of 6 words.
- On (8,2), the support stage returns UNSAT.
- Neither UNSAT result is certified; both serve only as consistency checks.
- Every lazily found (4,4) support passes the independent `check_support`.

**Measured (8,4) base size** (counts only): 18,272,256 variables and 36,413,441 clauses. With (H_d3) the count
is 45,457,409 clauses. The lazy clauses have 4 literals each. This is 25× fewer clauses than the eager encoding
before any lazy clauses are added.

**Performance (observations, not claims).** The lazy encoding is slower on the small cases.
- **(4,4):** 200 supports took 2.9 s, against 0.5 s for the eager encoding. It needed 134 rectangle rounds and
  9,692 lazy clauses (manual run).
- **(6,4) with `--dmin 2`:** the first `solve()` of the lazy base instance had not returned after about 15
  minutes and was stopped (manual run, not archived). The eager encoding produced 10 supports in 278 s
  (`draft2_checks.out`).

The K22 pair variables evidently drive propagation. **We therefore did not run either encoding on (8,4).** A
timeout there would carry no information.

---

## 5. Status summary

Columns: **S** = needs only (S); **P** = also uses (P); **H** = also uses (H_d3), which is known only via the
board's unverified Lean proof and which, by its description, itself uses phase identities.

| statement | needs | status |
|---|---|---|
| Thm 1: branch nonempty ⟺ ∃C with (S)∧(P); constant modulus WLOG in the branch | I1 | **proved** (reviewed) |
| Prop 2: exact two-sided decision of (P), checkable certificates | — | **proved**; validated on small cases |
| Lemma 3(1) propagation | S | **proved** |
| Lemma 3(2′): ≤1 mate per context and per component of $G_p$ | S | **proved** |
| ≤2 mates per pattern | S+H | **proved** |
| ≤1 mate per pattern (global uniqueness) | S+P+H | **proved** (via 3(4)); **open** under S or S+H |
| Lemma 3(3) shared components bipartite | S+P | **proved** |
| Lemma 3(4,5): $U_q=U_p$, connected bipartite Latin halves, 8 pairs/class, cascade | S+P+H | **proved**, conditional on H |
| Lemma 4 profile, $\bar r\le14/3$, ≤1194 distance-3 pairs | S+H | **proved**, conditional on H |
| ≤149 twin classes | S+P+H | **proved**, conditional on H |
| Lemma 5: diagonal and transport graphs bipartite | S+P | **proved** |
| Λ-parity ≡ twin parity in (8,4) | S+H | **proved** (§3.2 remark) |
| Lemma 6: only τ8, τ7 triangle types pass the fibre bound; neither occurs in an (S)+(P) support | S (classification) / S+P (exclusion) | **proved** by exhaustive exact enumeration |
| Eager and lazy SAT encodings of (S) | exact, symmetry-safe | validated on (4,2) and (6,2); (8,4) sizes measured, not run |
| "Twin parity explains all observed obstructions" (draft 1) | — | **retracted**; false already for (4,2) |
| "Odd $\mathcal D$ or Λ cycle explains all observed obstructions" | — | observation on (4,2), (6,2) and a (4,4) sample only |
| (8,4): ∃C satisfying (S) | — | **open** |
| (8,4): ∃C satisfying (S) and (P) | — | **open** |

Restricted results, i.e. those using H, `--dmin`, or samples, are never used to infer anything unconditional.

---

## 6. Remaining gap and next concrete steps

1. **Support feasibility of (S) for (8,4) is undecided.**
   - Neither SAT encoding is practical as it stands: the eager one has $9\times10^8$ clauses, and the lazy one
     has $3.6\times10^7$ base clauses but propagates poorly.
   - The candidate reductions from draft 1 §6 remain unimplemented: the twin-free/twinned case split,
     decomposition by 3-set fibres, and a label-based K22 encoding with orbit-wise symmetry breaking.
   - Any UNSAT claim would need a checked DRAT/LRAT proof, plus archived phase-clause witnesses for any phase
     cuts. None exists.
2. **Global twin uniqueness under (S) alone** is open (Lemma 3(2′)). A support-only proof would make the
   "8 pairs per class" count independent of (P). A two-mate support would show that support feasibility and
   phase realizability genuinely diverge at this point.
3. **(H_d3).** By the board's description, its proof uses phase identities. A support-only proof, or a
   counterexample in (S), would sharpen every "S+H" row above. We have not re-checked the Lean proof.
4. **Twin-free phase obstructions in (8,4).** Lemma 6 classifies only the triangles. Two further questions are
   open: whether τ8/τ7 configurations are forced in every support satisfying (S), and whether longer odd
   $\mathcal D$-cycles or non-cycle certificates occur. A positive answer to the first would be a new exact
   obstruction for the branch. Nothing here suggests either answer.
5. **Not done here, deliberately:**
   - three-point or 4-copy SDP, which is separate work;
   - any assumption that distance-three neighbours vanish;
   - restricted symmetric (8,4) SAT runs, which would give restricted results only.

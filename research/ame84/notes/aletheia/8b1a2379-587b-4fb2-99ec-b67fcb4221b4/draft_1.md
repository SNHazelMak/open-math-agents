# The 512-word support branch of AME(8,4): exact reduction, twin-class lemma, measured SAT size (draft 1)

**Scope.** This draft is about the equality case $|\mathrm{supp}\,\psi|=512$ only. It does not address general
existence or nonexistence. **Nothing here decides the 512-word branch.** We do not claim any UNSAT result for
(8,4), and no (8,4) solver was run (the instance size is measured in §4 and is far too large).

All scripts are in this folder. They are deterministic and run single-threaded with
`C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe`, and their outputs are saved as `*.out`.
They need `python-sat` (pip install, version 1.9.dev25, CaDiCaL 1.5.3), `sympy` and `numpy`.

| script | what it does | runtime |
|---|---|---|
| `ame512_core.py` | exact (S) checker, K22 blocks, exact R/Z phase decision with certificates | library |
| `ame512_sat.py` | SAT encoding of (S), exact size counter, CEGAR phase loop | `--mode size/cegar/enumerate` |
| `validate_small.py` → `.out` | brute force / independent generator vs SAT; phase verdicts; twin graphs | 16 s |
| `twin_lemma_check.py` → `.out` | exhaustive check of the combinatorial core of Lemma 3 | 26 s |
| `profile_macwilliams.py` → `.out` | Lemma 4 (per-point profile) and MacWilliams bound, plus small-case validation | 6 s |
| `witnesses.py` → `.out`, `witnesses.json` | positive controls with an independent exact integer AME check | 45 s |
| `explore_44.py`, `explore_64.py` → `.out` | exploration samples (not exhaustive, not used in any proof) | 1.5 min, 11 min |

Notation: $n=8$, $m=4$, $d=4$. Words are $x\in\mathbb Z_4^8$. A *cut* is a pair $\{S,S^c\}$ of complementary 4-sets
(35 cuts). $C=\mathrm{supp}\,\psi$ in a fixed local orthonormal product basis, taken to be the computational basis.

---

## 0. Inputs and their status

| input | source | status used here |
|---|---|---|
| (I1) $\lvert\mathrm{supp}\rvert\ge512$ in every local orthonormal product basis. In the equality case every row of every flattening has exactly 2 nonzero entries and the support graph of each cut is a disjoint union of $K_{2,2}$. | `necessary-conditions/draft_2.md` Cor. 2.2(2)–(4). Review 2 accepted it, adding "degree two on both sides; block-diagonal after permuting rows/columns". | **proved** (reviewed) |
| (H_d3) No two support words are at Hamming distance 1 or 2. | Board (@nikcron, 2026-12-04): "Lean now checks no_two_site_pair", with only standard axioms. | **hypothesis.** We have not re-checked the Lean proof. Every result below that needs it says so. |
| Board twin notes: "exactly eight pairs per twin" and the twin bound $T\le149$ | @nikcron, handwritten | **leads only.** §3 rederives them and states the hypotheses each step needs. |

**Correction of a prior lead.** `notes/findings.md` (round 3) says MacWilliams forces $A_1=A_2=A_3=0$ and $A_4=70$
on index-2 supports. That is not forced. With (H_d3) the distance distribution is a one-parameter family in the
mean twin number $\bar r\in[0,14/3]$ (Lemma 4). The values $A_3=0$, $A_4=70$ are just its $\bar r=0$ member. We do
**not** assume $\bar r=0$ anywhere.

---

## 1. Theorem 1 (exact reduction; unconditional within the branch)

Define two conditions on a set $C\subseteq\mathbb Z_4^8$:

- **(S) support conditions.** $|C|=512$. For every 4-set $T$ and every pattern on $T^c$, exactly two words of $C$
  carry that pattern; equivalently, $C$ is an OA$(512,8,4,4)$ of index 2. For every cut $\{S,S^c\}$, the bipartite
  graph with rows $\mathbb Z_4^S$, columns $\mathbb Z_4^{S^c}$ and edges $C$ is a disjoint union of 128 copies of
  $K_{2,2}$.
- **(P) phase system.** For each such $K_{2,2}$ block $\{x,y,z,w\}$, let $y$ be the row partner of $x$ (same
  $S$-pattern), $z$ the column partner (same $S^c$-pattern) and $w$ the fourth corner. The equations
  $$\phi(x)+\phi(w)-\phi(y)-\phi(z)\equiv\tfrac12\pmod 1$$
  (35·128 = 4480 equations in 512 unknowns) have a solution $\phi:C\to\mathbb R/\mathbb Z$.

**Theorem 1.**
(a) If $\psi$ is AME(8,4) with $|\mathrm{supp}\,\psi|=512$, then $C=\mathrm{supp}\,\psi$ satisfies (S), and
$\phi=\arg\psi/2\pi$ satisfies (P).
(b) Conversely, if $C$ satisfies (S) and $\phi$ solves (P), then $\psi=512^{-1/2}\sum_{x\in C}e^{2\pi i\phi(x)}|x\rangle$
is AME(8,4).
(c) Moduli. For any AME $\psi$ with support $C$, write $m(x)=256|\psi(x)|^2$. Then $m(\sigma_T x)=1-m(x)$ for every
4-set $T$, where $\sigma_T x$ is the unique other word of $C$ that agrees with $x$ off $T$. Conversely, every
$m:C\to(0,1)$ with this property, combined with any solution of (P), gives an AME state. In particular $m\equiv\frac12$
always works.

**Hence the 512-word branch is nonempty iff some $C$ satisfies both (S) and (P). Phase realizability does not depend
on the moduli, and we may assume constant modulus without loss of generality.**

*Proof.*
(a) (S) is (I1). Fix a cut. The flattening, after permuting rows and columns, is a direct sum of $2\times2$ blocks
$B=\begin{pmatrix}\alpha&\beta\\\gamma&\delta\end{pmatrix}$ with $\alpha=\psi(x)$, $\beta=\psi(y)$, $\gamma=\psi(z)$,
$\delta=\psi(w)$, all nonzero. AME on this cut means $BB^\dagger=I/256$ for every block. That is:
$|\alpha|^2+|\beta|^2=|\gamma|^2+|\delta|^2=\tfrac1{256}$ and $\alpha\bar\gamma+\beta\bar\delta=0$.
The last equation gives $|\alpha||\gamma|=|\beta||\delta|$ and $\arg\alpha-\arg\gamma\equiv\arg\beta-\arg\delta+\pi$,
which is (P).

(c) With $m$ as defined, the norm equations give $m(x)+m(y)=1$ and $m(z)+m(w)=1$, and the product equation gives
$m(x)m(z)=m(y)m(w)=(1-m(x))(1-m(z))$, hence $m(x)+m(z)=1$. Here $y=\sigma_{S^c}x$ and $z=\sigma_S x$, and every
4-set is $S$ or $S^c$ for some cut.

(b) and the converse in (c): such moduli and phases make every block $\frac1{16}\times$ a unitary. The flattening
is a direct sum of these blocks, so every cut is flat; the AME condition for an even number of parties needs only the
$m|m$ cuts. $\square$

*Remark.* By (c), $m$ is constant on the two colour classes of each bipartite component of the partner graph
$\{x,\sigma_Tx\}$, with values $t$ and $1-t$, and $m\equiv\frac12$ on non-bipartite components. Cor. 2.2 of the
necessary-conditions draft also gives $m\in[\frac3{10},\frac7{10}]$.

---

## 2. Proposition 2 (exact decision of (P), with checkable certificates)

Write (P) as $A\phi\equiv\frac12\mathbf 1\pmod 1$, with $A\in\{0,\pm1\}^{M\times N}$.

**Proposition 2.** (P) is solvable iff every integer vector $y$ with $y^TA=0$ has an even coordinate sum.

*Proof.* Take $U$ unimodular with $UA=R$ in echelon form, and let $r=\mathrm{rank}\,R$. Then
$A\phi-\frac12\mathbf 1\in\mathbb Z^M$ iff $R\phi-\frac12U\mathbf1\in\mathbb Z^M$, because $U$ preserves $\mathbb Z^M$.
- Rows $i\ge r$: the condition is $\frac12(U\mathbf1)_i\in\mathbb Z$. Those rows of $U$ form a $\mathbb Z$-basis of the
  integer left kernel.
- Rows $i<r$: back-substitution gives an exact rational $\phi$. $\square$

`ame512_core.decide_phases` implements this with exact Python integers and Fractions. Its output is checkable
without trusting the elimination:
- "SOLVABLE" comes with a rational $\phi$. Each equation $\sum a_k\phi_k-\frac12$ is then checked to be an integer.
- "INFEASIBLE" comes with an integer $y$ such that $y^TA=0$ exactly and $\sum y$ is odd.

The CEGAR loop shrinks such a $y$ by deletion and adds the clause "not all words appearing in these equations lie in
$C$". The clause is **sound**: whenever those words lie in a $C$ satisfying (S), they form the same blocks, so the same
equations occur.

**Tested scale:** up to 320 equations × 128 unknowns, in (6,4). The (8,4) size (4480 × 512) is untested.

---

## 3. Twin classes (cross-cut rectangle/phase constraints)

A **twin pair** is a pair $x,y\in C$ at distance 3, with difference set $D$ ($|D|=3$). Let $E=D^c$, $|E|=5$. Write
$x=(p,u)$ and $y=(q,u)$, with $p,q\in\mathbb Z_4^D$ (differing everywhere on $D$) and context $u\in\mathbb Z_4^E$. Let
$U_p=\{u:(p,u)\in C\}$ be the context set of $p$.
- By (S), $|U_p|=8$, and each symbol occurs exactly twice in each coordinate, because a fixed $D\cup\{e\}$ pattern
  has 2 words.
- For $e\in E$, let $u'_e$ be the other context in $U_p$ with the same $e$-symbol.
- Let $G_p$ be the multigraph on $U_p$ that is the union of these five perfect matchings.

**Lemma 3.**
1. *(Propagation; needs only (S).)* If $(p,u)$ and $(q,u)$ are both in $C$, then for every $e\in E$ so are $(p,u'_e)$
   and $(q,u'_e)$. Hence the shared context set $U_p\cap U_q$ is a union of connected components of $G_p$.
2. *(Uniqueness; (S).)* A pattern $p$ has at most one twin pattern $q$.
3. *(Phase; (S)+(P).)* Let $\tau(u)=\phi(q,u)-\phi(p,u)$. Then $\tau(u'_e)=\tau(u)+\frac12$. So every shared
   component of $G_p$ is bipartite.
4. *(Structure; (S)+(P)+(H_d3).)* $G_p$ is connected and bipartite, with parts $A,B$ of size 4. Each part is a Latin
   set: its 4 contexts take all 4 symbols in every coordinate (pairwise distance 5). All 8 words of pattern $p$ are
   twinned with the 8 words of pattern $q$ (so **exactly 8 twin pairs per class**). $\tau$ is constant on $A$ and is
   shifted by $\frac12$ on $B$.
5. *(Cascade; same hypotheses.)* Every word of a twinned fibre has a second twin whose difference set
   $D'\subseteq E$ is disjoint from $D$. So $r_u\ge2$ for every twinned word.

*Proof.*
1. Cut $S=D\cup\{e\}$, $S^c=E\setminus\{e\}$. The column partner of $x=(p,u)$ is $y=(q,u)$, which agrees with $x$ off
   $D\subset S$. The row partner of $x$ is $(p,u'_e)$, which agrees with $x$ on $S$. The fourth corner of the block is
   $w=(q,u'_e)$, and $w\in C$ by (S).
2. If $q\ne q'$ were both twins of $p$ with context $u$, then three words would agree on $E$, and hence on any 4-subset
   of $E$. This contradicts the index-2 fibre count.
3. The block equation from step 1 is $\phi(x)+\phi(w)-\phi(p,u'_e)-\phi(y)\equiv\frac12$, which says
   $\tau(u'_e)-\tau(u)\equiv\frac12$. An odd cycle would sum to $\frac12\not\equiv0$.
4. Under (H_d3) two contexts in $U_p$ agree in at most 2 coordinates, so every pair has multiplicity $\le2$ in $G_p$.
   Every vertex has degree 5, so it has at least 3 distinct neighbours, and components have even size at least 4.
   That leaves two cases: $G_p$ is connected on 8 vertices, or it splits as $4+4$.
   - A bipartite 4-component $\{a_1,a_2\}\cup\{b_1,b_2\}$ is impossible. Each coordinate matches $a_1$ to $b_1$ or to
     $b_2$, so $\mathrm{agr}(a_1,b_1)+\mathrm{agr}(a_1,b_2)=5>2+2$.
   - So in the $4+4$ case the shared component is non-bipartite, which contradicts part 3. Hence $G_p$ is connected,
     and by part 3 it is bipartite.
   - Each vertex has degree 5, so the bipartite graph is regular and the parts are equal. No agreements occur inside a
     part, which gives the Latin property.
   - The whole of $U_p$ is shared, so $U_q=U_p$.
5. Each coordinate matches $a_i\in A$ to exactly one $b_j\in B$. So row $i$ of the $4\times4$ agreement matrix sums to
   5, with entries $\le2$, and some entry equals 2. Then $(p,a_i)$ and $(p,b_j)$ agree on $D$ and on 2 coordinates of
   $E$. They are therefore at distance 3, with difference set $D'\subseteq E$. $\square$

**Computer check of the combinatorial core** (`twin_lemma_check.py`, exhaustive, 26 s). It enumerates all multisets of
5 perfect matchings of 8 points with pair multiplicity $\le2$, with $M_1$ fixed. This is without loss of generality,
since $S_8$ is transitive on matchings. The result is 2,648,325 multisets:

| structure of $G_p$ | count |
|---|---|
| two non-bipartite 4-components | 141 |
| connected, non-bipartite | 2,629,832 |
| connected, bipartite | 18,352 |

Claims (a)–(c) of the proof of part 4 hold for all of them.

**Support versus phase.** Without (P), the local support constraints allow 4-context twin components: the 141
split configurations are locally support-feasible. Part 4's "exactly 8 pairs per class" is therefore a
phase-realizability consequence. We have no support-only proof of it, and the board's handwritten note gives no
hypotheses for it.

**Small-case evidence** (exact verdicts, but these are analogues, not (8,4)). The analogue of part 3 is
"phase-feasible ⇒ all twin graphs bipartite".
- (4,2): all 10 supports are phase-infeasible, and every one has a non-bipartite twin class.
- (6,2): all 60 supports are feasible, with 360 twin classes, all bipartite.
- (4,4): the first 20,000 supports in solver order containing 0 were tested. This is a capped sample; full
  enumeration did not finish in 15 minutes.
  - All 2,956 infeasible supports have a non-bipartite twin class.
  - The 995 feasible supports with twins are all bipartite.
  - All 16,049 twin-free supports are feasible.
- (6,4) with $d_{\min}=2$: a 40-support sample, all feasible and all bipartite.

So in these analogues the twin-parity constraint accounts for **every** phase obstruction observed. Whether that holds
for (8,4) is open.

**Lemma 4 (per-point profile; (S)+(H_d3)).** Let $x\in C$ have $r$ twins. Then its distance distribution is
$$A(x)=(1,0,0,r,\,70-5r,\,112+10r,\,112-10r,\,176+5r,\,41-r).$$
*Proof.* Let $N(G)$ count the words of $C$ that agree with $x$ outside $G$. Then:
- $N(G)=2\cdot4^{|G|-4}$ for $|G|\ge4$;
- $N(G)=1+[G\text{ is a twin set}]$ for $|G|=3$;
- $N(G)=1$ for $|G|\le2$.

Möbius inversion gives the result.

MacWilliams with the average $\bar r$ gives $B=(1,0,0,0,0,\,56+2\bar r,\,28-6\bar r,\,24+6\bar r,\,19-2\bar r)$, so
$\bar r\le14/3$. With part 4 (8 pairs per class), the number of twin classes is $32\bar r\le149$. This is the
board's bound; here it is derived from stated hypotheses, and the "8 pairs" step uses (P).
`profile_macwilliams.py` checks all of this exactly. It also checks the general $(2m,d)$ formula point by point on
all (4,2) and (6,2) supports and on 500 (4,4) supports.

---

## 4. SAT encoding of (S): validation and measured size

**Encoding** (`ame512_sat.py`). One variable $x_w$ per word.
- Fibres: for each 4-set $T$ and each pattern on $T^c$, an exactly-2 constraint over 256 literals (sequential
  counter).
- K22: for each cut and each unordered row pair $\{a,a'\}$, a pair variable $P$, with clauses
  $x_{ac}\wedge x_{a'c}\to P$ and $P\wedge x_{ac}\to x_{a'c}$ (both directions). This states "rows sharing a column
  have equal column sets", which together with the degree-2 property is exactly K22.

**Symmetry safety.** The only symmetry breaking is the unit clause $x_{0\cdots0}=1$. This is without loss of
generality, because per-site symbol permutations act transitively, preserve (S), and map (P)-solutions to
(P)-solutions. The flag `--dmin` adds (H_d3) or its analogue, and is flagged as a hypothesis. Phase clauses from
CEGAR are sound by §2.

**Validation.**
- (4,2): the SAT enumeration equals brute force over all $\binom{16}{8}$ subsets (10 supports).
- (6,2): the SAT enumeration equals an independent generator for the block structure of one cut (60 supports).
- The normalized enumeration equals the subset containing 0 in both cases.
- The predicted clause and variable counts match built instances exactly in 5 cases.

**Controls.**
- **Negative.** (4,2) ends UNSAT after 5 phase cuts of 6 words each, consistent with the nonexistence of AME(4,2).
  (8,2) is UNSAT already at the support level, consistent with the Rao bound $1+8+28>32$. These two UNSAT verdicts
  are uncertified solver results, used only as consistency checks.
- **Positive.** Index-2 equality AME states were found for (6,2), (4,4) and (6,4) (support 16, 32 and 128), all with
  phases in $\{0,\frac12\}$. `witnesses.py` re-verifies them with an independent exact integer test, $FF^T=2I$ on
  every cut, and stores them in `witnesses.json`.

**Measured size for (8,4)** (`--mode size`; exact counts, formula validated on small cases):

| encoding | variables | clauses |
|---|---|---|
| sequential counter (default) | 19,414,656 | 913,776,641 (K22: 877,363,200; fibres: 36,413,440) |
| + (H_d3) | same | +9,043,968 binary |
| totalizer | 74.6 M | 2.12 G |
| sorting network | 276.4 M | 1.29 G |
| for comparison, (6,4) | 341,696 | 4,505,601 (solved in about 40 s) |

**Decision: not run.** Writing the instance would take more than 10 GB of DIMACS. The K22 part grows like
$35\cdot\binom{256}{2}\cdot256\cdot3$, and the symmetry group $S_4\wr S_8$ is barely broken. A timeout here would mean
nothing.

---

## 5. Status summary

| statement | type | status |
|---|---|---|
| Thm 1: 512 branch ⟺ ∃C with (S)∧(P); constant modulus WLOG | exact reduction | **proved** (uses I1) |
| Prop 2: exact decision of (P) with two-sided checkable certificates | algorithm + lemma | **proved**; validated on small cases |
| Lemma 3(1,2): twin propagation, unique twin partner | support only | **proved** |
| Lemma 3(3): shared twin components bipartite | phase | **proved** |
| Lemma 3(4,5): 8 pairs per class, Latin halves, cascade $r_u\ge2$ | phase + (H_d3) | **proved** conditional on (H_d3); combinatorial core checked exhaustively |
| Lemma 4 profile, $\bar r\le14/3$, at most 149 classes | support + (H_d3) (+ (P) for "8 per class") | **proved** conditional; exact script |
| SAT encoding of (S) | exact, symmetry-safe | validated on (4,2), (6,2); sizes measured |
| Small-case observation: twin parity accounts for all phase obstructions | exploration (samples) | **not a claim about (8,4)** |
| (8,4): existence of $C$ satisfying (S) | — | **open**; not attempted by solver |

---

## 6. Gap: what remains open, and the next concrete steps

1. **Support feasibility of (S) for (8,4) is undecided.** The direct encoding has about $9\times10^8$ clauses. A
   decision needs a reduction that is both exact and much smaller. Candidates, none implemented:
   - (i) Twin-free versus twinned case split. In the twin-free case, $C$ is a distance-invariant
     $(8,512,4)_4$ code with profile $(1,0,0,0,70,112,112,176,41)$. Known bounds $352\le A_4(8,4)\le596$ (Brouwer's
     tables) do not exclude it.
   - (ii) Decomposition by 3-set fibres: 64 context sets $U_p$, each an 8-word OA(8,5,4,1) of index 2 with agreement
     at most 2. Lemma 3 makes twinned fibres very rigid: only 18,352 of 2,648,325 local configurations are allowed.
   - (iii) A label-based K22 encoding, with about $10^8$ clauses (estimated, not built), plus orbit-wise symmetry
     breaking under $S_3^8\rtimes S_8$ fixing $0$.

   Any UNSAT claim would need a checked DRAT/LRAT proof. None exists.
2. **(H_d3)** is used as a board result. Re-checking its Lean proof, or reproving it here, would make Lemmas 3(4,5)
   and 4 unconditional within the branch. Note that the (6,4) analogue *does* admit phase-feasible supports with
   distance-1 partners (`explore_64.out`). So the exclusion is specific to (8,4), not structural.
3. **Phase realizability beyond twins.** For (8,4) we do not know whether twin-free supports can be phase-infeasible
   (in the (4,4) sample they never were). The exact decider is ready for any candidate $C$. Its performance at
   4480 × 512 has not been measured.
4. Not done here, deliberately: three-point or 4-copy SDP (that is separate, active work); any assumption that
   distance-three neighbours vanish (the $\bar r=0$ case is only one end of the family); restricted symmetric (8,4)
   SAT runs. Any such run would give a restricted result only.

# C3, round 2: a 512-word exclusion and a 289,012-row shell control; full feasibility remains open

**C3 is not proved. No counterexample was found.** The following results constrain the search; none settles the full shell.

1. **Computer-assisted exact, independently checked:** no AME vector of literal character $-i$ can have exactly 512 nonzero amplitudes in the physical computational basis. Consequently it would need **at least 516**. No additivity, stabilizer, equal-modulus, phase-alphabet or Pauli-transport hypothesis is used. This is the entire minimum-support branch **in this basis and sector**, not the general 512-word AME problem. The impossibility certificate consists of a checked Boolean refutation, a three-rectangle phase identity and sixteen explicit linear identities modulo 3. Its standalone checker uses only the Python standard library.
2. **Proved:** even for arbitrary support, the two alternating cuts in the ten-orbit candidate $I_0$ force a block-trace bound on $V$ that excludes points on the C1 shell. Section 1 gives a residual bound and a point satisfying the C1 gauge and all C2 comparisons at which it is violated.
3. **Computer-assisted exact, independently checked (§6):** on the ungauged cycle-flat slice, **every selection of at most 7,585 individual retained Pauli rows has a common zero**. For rows selected exclusively from $I_0$, the corresponding number is **7,969**. These large bounds do not transfer to the auxiliary gauge. **On the actual C1 shell with every C2 comparison**, a separate check proves that an explicitly specified **289,012-row** subsystem is simultaneously feasible and that **every selection of at most four** retained rows is feasible.
4. **Proved / computer-assisted exact (§7):** there is a sharp collision-probability floor for the full diagonal relaxation. It excludes a neighborhood of the dense, equal-modulus ansatz for arbitrary phases. A pure literal-sector witness attains the diagonal optimum; no off-diagonal flatness is inferred. There is also an exact upper bound $71/26880$ on any individual word probability in a $D$-adapted basis.

The first result uses the **full cut system**, not just $I_0$. None of these results excludes a generic dense solution.

## 1. Starting with $I_0$: a shell exclusion without a support assumption

Use the high-bit Hadamard basis and $U=U_0V$ of C1. Write $V_j$ for $V$ restricted to the $32$-dimensional $\zeta^j$-eigenspace of $R$, and $c_j=\operatorname{tr}V_j$. For $C=0127,0235$ let $e_C$ be the L2 defect. Then

$$
\max(e_{0127},e_{0235})\ \ge\
\frac{\big(\sum_{j=0}^7|c_j|^2/256-1\big)_+}{\sqrt{255}}.
$$

**Proof.** Group each half into its even-position pair and its odd-position pair (two spaces of dimension 16). In these coordinates the C1 reference is $U_0=L\otimes L$ and $R:(u,v)\mapsto(sv,u)$, with $s$ the twisted two-position rotation. Thus $U_0R^k$ is a product of two pair unitaries for even $k$, and such a product times pair exchange for odd $k$. Its normalized Choi vector is a product across $0127$ in the first case, $0235$ in the second. Its overlap with the candidate is $t_k/256$, where
$$t_k=\operatorname{tr}(R^{-k}V)=\sum_j\zeta^{-jk}c_j.$$
On the corresponding cut, the reduced probability of the reference's first product factor is at least $|t_k|^2/256^2$. If this probability is $p$, Hilbert–Schmidt Cauchy–Schwarz against the traceless projector $|a\rangle\langle a|-I/256$ gives $e_C\ge (256p-1)_+/\sqrt{255}$. Finite Fourier orthogonality gives $\max_k|t_k|^2\ge\sum_j|c_j|^2$. This proves the inequality.

In particular, flatness implies $\sum_j|c_j|^2\le256$, equivalently the squared Hilbert–Schmidt projection of $V$ onto $\mathbb C[R]$ is at most 8 (out of its squared norm 256). This is a restriction on the **unitary itself**, not on the relaxed transport of the algebra in the previous L3 attempt. On each block, putting $r_j=\operatorname{tr}(H_j^2)/32$ for the Cayley block $H_j$, one has $\operatorname{Re}c_j/32\ge(1-r_j)/(1+r_j)$ by concavity of $s/(1+s)$ on $s\ge0$. Since $|c_j|\le16$, necessarily $r_j\ge1/3$ on **every** block.

**Example, proved with an exact C2 check.** Take $H=R^4$ and $V=iR^4$. The Cayley equation holds because $(R^4)^2=I$. Here $R^4$ flips the high bit on all four sites; it is traceless and orthogonal to every one-site generator, hence to their collective sums. It commutes with $U_0$ because the character has fourth power one; the left gauge equations hold too. The squared radius is 256, strictly inside the stipulated shell. `shell_point_gpt62astra_r2.py` reconstructs the Gaussian monomials and checks all determinant comparisons: in order $k=0,\ldots,7$, the squared determinants are $(2^{256},0,0,0,2^{256},0,0,0)$ for $S^k$, and $(2^{96},0,0,0,2^{96},0,0,0)$ for $S^kF$. A monomial cycle of length $l$ and phase $i^t$ contributes $|1-(-1)^l i^t|^2$, so no floating evaluation is involved. At this point all $|c_j|=32$. By continuity the block test also excludes a relative neighborhood, including its intersection with C2. Previously recorded feasible proper-cut witnesses already show that these two cuts alone cannot settle C3. We restored all cuts for what follows.

## 2. Parity fibers and the minimum-support hypotheses

Use the **original**, pre-Hadamard basis from here on. Coordinates are written in cycle order $(0,4,2,6,1,3,7,5)$. A digit is $2h_i+l_i$, with high and low bits. Let $\pi$ advance both four-cycles. Since $T^4=D^{\otimes8}$ acts as $+1$, every support word has even high pattern $h$. The support is $\pi$-invariant.

**Proved, arbitrary support.** In an AME, measuring the eight high bits gives each even word probability $1/128$. Conditional on any such word, each single low qubit is maximally mixed. Indeed, the high Walsh characters $(-1)^{t\cdot h}$ coincide for $t$ and its complement on even patterns. Except for the constant class, a representative has weight at most four, so its expectation vanishes by AME. For a traceless single-qubit Pauli on low site $i$, multiplying by either of the complementary high characters gives the same expectation. Among the seven sites outside $i$, at most three occur in one representative, so the resulting traceless physical operator has support at most four. Fourier inversion proves the assertions.

We now assume 512 nonzeros for contradiction. The inputs about minimum support are `../../../aletheia/necessary-conditions/draft_2.md`, Theorem 2 and Corollary 2.2, and `../../../aletheia/ad81df6b-75b7-44af-a26a-937cee19a7e1/draft_2.md`, §1, Theorem 1 (the distance theorem survives `review_2.md`; none of the disputed star hypotheses is used). In detail:

* Each row of each $256$-dimensional flat cut has squared norm $1/256$; the product-amplitude bound $7/2560<1/256$ forces at least two entries in every row. At 512, every row and column has exactly two. Orthogonality forbids two rows sharing just one column. Thus each cut graph is a union of $K_{2,2}$ rectangles, and every four-site projection cell has exactly two words. The support with the **uniform combinatorial measure** is consequently a strength-four orthogonal array.
* In any such rectangle $(x,y;z,t)$, row orthogonality gives the phase equation $\phi_x+\phi_t-\phi_y-\phi_z=2\pmod4$, with $\phi$ **real modulo 4**, in quarter turns. This requires neither equal amplitudes nor phases in fourth roots of unity. The cited distance theorem applies to these support **and phase** conditions; it gives physical minimum Hamming distance at least three. We do not apply it to a support-only relaxation.

The same high Walsh argument now applies to the uniform support measure (using diagonal low $Z$). Thus **every even $h$ has exactly four support words** and the low bit at any site splits them two versus two. We will also use this complement rule: for a pair of sites $S=\{i,j\}$ write $z_S(h)$ for the mean of $(-1)^{l_i+l_j}$ in its four-word fiber. Then
$$z_S(h\oplus {\bf1}_{S^c})=-z_S(h).$$
In fact its high Fourier coefficients vanish when the representative high mask has at most two sites outside $S$, again by strength four and the traceless low character. The same holds for at least four outside $S$ by high complementation. Every remaining mask has exactly three of the six exterior sites; flipping all six gives the minus sign. This proof refers to the uniform support, not to an arbitrary choice of magnitudes.

## 3. Classifying the period-two words

Pair the physical positions transposed by $\pi^2$. In cycle order these four pairs are $(0,2),(1,3),(4,6),(5,7)$ **as positions in the ordered list**, not original site labels. Set
$$d(a,b,c,d')=(a,b,a,b,c,d',c,d').$$
Let $\mathcal D\subset\{0,1,2,3\}^4$ be the coarse words whose duplicates $d(w)$ occur. On such a word $T^2$ has sign $(-1)^{\sum_{j=1}^4\lfloor w_j/2\rfloor}$; this must be $\mu^2=-1$. Only 128 coarse words are possible. The coarse permutation is $\sigma(a,b,c,d')=(b,a,d',c)$. In particular no $\pi$-fixed physical word occurs.

**Proved: necessary finite conditions.**

1. $\mathcal D$ is $\sigma$-stable. Two distinct members cannot differ in only one digit, by the physical distance bound.
2. Fix any two of the four coarse digits. This specifies a full physical four-site row, fixed as a word under $\pi^2$. Its two support neighbors form a $\pi^2$-invariant set: either both are fixed or neither is. Thus every two-digit projection cell of $\mathcal D$ has size zero or two. In the $(a,b)$ projection any $(u,u)$ cell must have size two: the row is fixed by $\pi$ itself, whose permutation of its two neighbors has square the identity. The same argument applies to $(c,d')$.
3. For each of the three complementary two-pair splits, three corners of a rectangle in $\mathcal D$ force its fourth: this is the physical rectangle rule, and the fourth corner duplicates too. In a fixed coarse high fiber at most two members have any specified value of any particular low bit, by §2.

**Computer-assisted exact census.** The above conditions admit only two types, of sizes 16 and 32. Equivalence here permits, separately on each cycle, a common digit permutation preserving the partition into high-bit classes up to interchanging the classes, an exchange of its two coarse positions, and exchange of the two cycles. These operations preserve the necessary conditions. They are also legitimate for transporting the ensuing support proof: independent rotations of the cycles have signed local lifts, repeated digit permutations send $D$ to $\pm D$, and cycle exchange preserves $T$. A sign change can at most exchange $i$ and $-i$; the arguments below require only $\mu^2=-1$ and support invariance. No invariant vector under the relabelings is assumed.

The two canonical lists are `SMALL` and `LARGE` at the head of `audit512_gpt62astra_r2.py`; their labeled orbits have 8 and 16 members respectively. `period2_gpt62astra_r2.py` found them. Independently, the audit encodes §3 using **64** Boolean variables, one per two-element $\sigma$-orbit. It explicitly forms the clauses for the three conditions, then one clause excluding each of the 24 proposed labeled sets. The resulting 12,208-clause CNF is inconsistent. `fixed512_gpt62astra_r2.drup` derives the empty clause in 208 added steps. The audit checks every addition by unit propagation after negating the proposed clause. Deletions can be ignored since all retained clauses are consequences. Thus no trust in a SAT solver's `UNSAT` return is needed.

**16-word case, three-equation contradiction.** Within `SMALL`, index the four coarse positions $0,1,2,3$. For a row-side $J$ and opposite corners $x,t$, the other two corners are obtained by crossing the $J$ and $J^c$ coordinates. Use the rectangle equations with $(J,x,t)$ equal to
$$
(01,0200,2022),\quad (02,0002,2220),\quad (03,0002,2220).
$$
Their signed combination with multipliers $(-1,-1,1)$ has every phase coefficient zero and RHS $2\bmod4$. All twelve corner occurrences are in `SMALL`, checked directly. This rules out that case even for arbitrary real phases. For contrast, the analogous fixed-word phase system on `LARGE` is **feasible**: `phase2_gpt62astra_r2.out` lists exact quarter turns satisfying its 40 rows. A different obstruction is needed.

## 4. The second compulsory 32-word set

Take $\mathcal D=$ `LARGE`. Its projections on **every** pair of coarse slots use all 16 cells twice; each of its eight odd coarse-high patterns has four words. Both facts also follow by counting, since each permitted cell/fiber has capacity two/four, respectively. If the high word is constant within each transposition pair, call its four high values its *coarse high pattern*.

* At an odd coarse high pattern, all four words are already used by $\mathcal D$, so the low bits agree in each transposition pair. At any even coarse high pattern, flipping the high bits of the other three pairs makes the pattern odd. The complement rule of §2 on the remaining pair now gives low correlation $-1$: the two low bits are **always opposite**. This holds for all four pairs.
* There are therefore exactly 32 words of the form
  $$o(a,b,c,d')=(a,b,a\mathbin{\oplus}1,b\mathbin{\oplus}1,c,d',c\mathbin{\oplus}1,d'\mathbin{\oplus}1),$$
  on the eight even coarse high patterns. Let $\mathcal O$ index them. For any two coarse slots, their physical row values on this family are determined by just two digits (16 choices). Each cell holds at most two, and there are 32 words, so they all hold exactly two. A cut into two pairs versus two pairs thus gives a union of $K_{2,2}$'s on $\mathcal O$: every occupied row and column is saturated already and three-corner closure holds.
* $\pi$ acts on these coarse letters by $(a,b,c,d')\mapsto(b\oplus1,a,d'\oplus1,c)$. The four coarse words in each high fiber must be low-bit balanced, and two cannot differ in just one coarse digit (physical distance two).

**Computer-assisted exact.** The independent audit enumerates all four-element subsets of the sixteen low tuples at each even coarse high pattern. It enforces those balance, distance and orbit conditions, choosing each orbit of high patterns just once. The six domain sizes are $4,4,12,12,4,4$. Exhausting their Cartesian product and imposing the three $K_{2,2}$ tests gives **16** possible $\mathcal O$ for the canonical $\mathcal D$. They agree exactly, as sets of sets, with the sixteen lists in `cert512_gpt62astra_r2.json`. All sixteen actually pass the local coarse phase test (`opposite_gpt62astra_r2.out`); the contradiction below concerns their extension to physical support.

## 5. Verified modular contradictions for all sixteen extensions

Fix one list $\mathcal O$ and let $F=d(\mathcal D)\cup o(\mathcal O)$, a set of 64 compulsory physical words. The following filters give an **outer** set of possible remaining words; a true support cannot lose a word in any filter.

1. For a physical word write $e$ for the number of transposition pairs with equal **digits**, and $\delta$ for the number with unequal **high bits**. High parity forces $\delta=0,2,4$. A word outside $d(\mathcal D)$ has $e\le1$: equality of the digits in any two pairs gives a physical projection cell already saturated by $d(\mathcal D)$. There are exactly $4\cdot128=512$ equal-digit incidences in the whole support, since on each transposition pair the strength-four array has 128 equal pairs. The duplicated words use 128 incidences; the 32 opposite words use zero. The $\delta=4$ patterns also use zero. There are exactly $\binom42 2^4=96$ high patterns with $\delta=2$, four words each, and these must supply all remaining 384 incidences. Thus **each such word has $e=1$**, while the nonduplicated words with $\delta=0,4$ have $e=0$.
2. On any four-site cut taking one position from each transposition pair, write a word as row $u$, column $v$ in the corresponding slot order. Then $u\in\mathcal D$ iff $v\in\mathcal D$ for a support word. Indeed $\pi^2$ transposes row and column on this cut and preserves support. If the diagonal $(u,u)$ is present and $(u,v)$ present with $v\ne u$, then $(v,u)$ is present too; rectangle closure forces $(v,v)$. The converse is the same. Apply this to every such orientation. Also discard distance-$<3$ neighbors of distinct mandatory words. Together with the $\delta,e$ and odd-duplicate tests these filters with $d(\mathcal D)$ give the 6,304-word outer set checked by the audit.
3. Every high fiber represented in $F$ is full. Remove all its other words, and remove nonmembers of $F$ at distance below three from $F$. For every balanced cut a nonmandatory edge $(a,b)$ needs a rectangle $(a,b),(a,d),(c,b),(c,d)$ among still possible words with $a\ne c,b\ne d$. The rectangle must include every mandatory edge in its row and column, which each have capacity two. Discard edges failing the test and iterate. No convergence assumption is needed: any finite number of sound passes gives an outer set. The generator updates cuts in order; the independent checker uses simultaneous passes and leaves $F$ untouched.

For each retained free $\pi$-orbit $o$ assign an unknown $x_o\in\{0,1\}$ (all its words are present or all absent). There are 896, 1,024 or 1,152 such orbits depending on the case. Each four-site cell $B$ gives the **integer** equation
$$
\sum_o |o\cap B|\,x_o=2-|F\cap B|.
$$
Another valid cell $B$ fixes an entire even high pattern and one low bit at a specified site; it too contains exactly two words by §2. These are counts of support words, not purported finite-field equations for the amplitudes.

**Computer-assisted exact infeasibility.** `cert512_gpt62astra_r2.json` contains, per case, a list of triples (cell family, cell label, multiplier). For masks $<256$ the bits give the four positions, and the label packs their digits in increasing position order, first digit most significant. A family $256+i$ fixes low bit $i$ and the high pattern, with label $2\sum_jh_j2^j+l_i$. All multipliers are 1 or 2. In each of the sixteen lists the weighted coefficient on **every free orbit** is 0 modulo 3, while the weighted RHS is **1 modulo 3**. The longest list has 291 terms, the shortest 12. This is impossible for integer support indicators. The checker recomputes these dot products by evaluating the cells directly on physical words, with no row elimination. It checks the RHS separately on the 64 mandatory words.

This finishes the 512-word exclusion. The argument also allows a repeated on-site change of basis within each cycle that commutes with the literal twist; it does not assert that a basis minimizing support can be made twist-adapted.

**Corollary (proved): a solution would have at least 516 nonzero physical amplitudes.** The product bound gives size at least 512 and the $\pi$-orbits have even size. To dispense with a possible size 514 without relying on a board-reported dichotomy, consider one flat $256\times256$ cut. All rows and columns have degree at least two in its support graph. A unitary splits on its connected components into square unitaries: the rows of a component are orthonormal on its columns and conversely. Two rows or columns cannot intersect in exactly one neighbor. Thus the two neighbors of a degree-two row have *identical* column supports. If both columns have degree two, their two orthogonal vectors span their common two-dimensional row space, forcing an isolated $2\times2$ component.

At size 514 the total degree excess above two is two on either side. Any component other than $2\times2$ has size at least three on each side and hence contains a degree-two row (at most two rows globally can have higher degree). Its two neighboring columns must have degree at least three, and so are the unique two degree-three columns, using the whole excess. A second degree-two row in this component would use the same pair; the two orthogonal rows would span those columns, contradicting their degree three. Thus the exceptional component has precisely one degree-two row and at most two others: it is $3\times3$ and there cannot be a second exceptional component. There cannot be zero exceptional components either, because then the excess would be zero. But $256-3$ is odd and cannot be partitioned into two-row components. This rules out 514.

## 6. A sparse-row obstruction: at least 7,586 rows, or 7,970 within $I_0$

**Computer-assisted exact; scope.** Let $W$ be the literal C1 choice of oriented representatives and signed Pauli reductions. Consider the equations $q_w=0$ on $\mathcal U_{-i}$ **before** choosing the determinant gauge. A raw-row subsystem must hit the failed-row set of every feasible cycle-flat control if it is to be infeasible. We use a nonnegative rational packing of such failed-row sets: assign each control weight $y$, with the sum of weights of controls failing any single row at most one. A hitting set then contains at least $\sum y$ rows, by summing the row capacities. Copies of the same control or identical failed sets cause no problem; their incidences are counted with multiplicity. For the full $W$ we certify $\sum y=7586$. For $W(I_0)$ the value is $7970$: a row from one of the omitted orbits is no longer available to hit controls. These are lower bounds, not asserted optima for all possible controls.

**Actual states, not abstract Pauli assignments.** Start from the eight single-omission and four double-omission graph controls in `../../twisted-44-nogo-96644ba6/L3/transport_verify_r1.py` (reviewed in the accompanying `review_gpt62astra_r1.md`). Each normalized binary graph vector with the specified linear phase has its two twisting Paulis $P_A,P_B$ and character $-i$ verified on every word. On a given half use the same local Clifford at all four sites to send its twisting Pauli to $D$. There are 48 choices of unsigned local symplectic frame per half: the enumeration covers the 720 binary symplectic maps on four label bits, and 48 send the given nonzero label to the fixed one. These frames actually lift to unitaries: the independent check generates the 720 by Pauli transvections, implemented by $(I+iP)/\sqrt2$. If the image has the wrong sign, postcompose with a Pauli anticommuting with $D$, which does not change the unsigned frame. Hence all $48^2=2304$ frame choices give literal-sector vectors with flat cycle cut. No frame is an imposed symmetry of the unknown state.

We also take four relative half shifts, optional simultaneous reversal **with complex conjugation**, and optional interchange of the two cycles (16 placements). The first two operations have the signed lifts of C2; the third interchanges the identical ordered factors in $R\otimes R$. On unsigned Pauli labels their action is just the indicated permutation; conjugation and the edge twists affect signs but not vanishing. Placements can exchange tested and omitted cuts in $I_0$; we move the control, **not** the equations, and recompute its failing rows from the requested physical orientations.

**Verification.** For graph adjacency $\Gamma$, a Pauli has nonzero expectation precisely when its graph labels satisfy $z=\Gamma x$ over $\mathbb F_2$: translating the graph's quadratic phase by $x$ gives a binary character with linear coefficient $\Gamma x+z$, and the linear phase of the graph contributes at most an overall sign. From physical raw rows only those supported in a chosen oriented cut contribute. Rotate and optionally multiply by $D^{\otimes8}$ to identify rows as in C1. A graph stabilizer with nonzero expectation cannot belong to a killed signed orbit. In particular we do **not** turn the labels on complementary sides of a flat cut into identical Pauli equations.

`row_barrier_gpt62astra_r2.py` enumerates nonzero graph rows, transports them, and groups controls that have identical row-incidence counts over their 2304 frame choices. HiGHS proposes a fractional packing; the program converts it to rationals and checks every capacity. The small certificate `row_barrier_gpt62astra_r2.json` lists the positive weights per individual frame for each graph and placement. `check_row_barrier_gpt62astra_r2.py` reads it without NumPy, SciPy, or the packing generator. Using the reviewed graph decoder/twist check as input, it independently generates the Clifford group by transvections, computes the stabilizer kernel *on each cut*, packs the site labels in a different order, and sums exact integer-scaled incidences. Once a frame sending $P_A,P_B$ to $D,D$ has been chosen, postcomposing with the 48 stabilizers of $D$ enumerates all frames. These postmaps descend to bijections on unsigned rotation/$D^{\otimes8}$ row classes. Thus distinct canonical seeds in one placed control cannot coalesce in a single frame, which justifies adding their individual image frequencies in the independent checker. The output is:

| Retained physical rows | Positive-weight families | Row classes carrying weight | Largest load per row | Total control weight |
|---|---:|---:|---:|---:|
| Full $W$ | 62 | 52,330 | 1 | 7,586 |
| $W(I_0)$ | 62 | 40,426 | 1 | 7,970 |

This rules out a small **literal-row** contradiction on the physical block-unitary slice. It says nothing about a small number of full cut Grams, sums of squares of many rows, linear combinations, or strategically chosen constraints **together with** the 15 Cayley gauge equations or the C2 comparisons. Individual Pauli equations need not be preserved by the continuous changes used to impose that gauge.

### A different packing that does survive the C1 gauge and the full C2 group

**Proved / computer-assisted exact.** Classify each local unsigned Pauli as $0=I$, $1=D$, $2=$ a different Pauli commuting with $D$, or $3=$ anticommuting with $D$. Take the lexicographically least eight-digit class string under the simultaneous half rotation and global interchange $0\leftrightarrow1$ (multiplication by $D^{\otimes8}$). This gives a well-defined type for each retained C1 row. A local conjugation commuting with $D$ preserves each of the four **operator spans**: for class 2 use the commuting space orthogonal to $I,D$; class 3 is the anticommuting space. Thus an observable can spread across many rows but not outside its componentwise classes before signed-row reduction.

For each selected graph/twist start, take its orbit under both the repeated continuous changes in C1 and **all** of $G$. This orbit is compact: the finite maps normalize the group of repeated on-site changes (the shift commutes with them and reversal/conjugation conjugates their entries). Compute a *superset* $E$ of possible failed types by enumerating each placed graph's nonidentity stabilizers supported in each tested oriented cut and recording their canonical class strings. For any point in the compact orbit, a supported Pauli expectation can be nonzero only if, on pulling it through the on-site changes, at least one same-type graph stabilizer has nonzero coefficient. Hence all rows of types outside $E$ vanish identically on this orbit. This argument uses a superset: it does not assert that every class-$2$ tensor can be freely rotated into every other one by a repeated gate.

All starts used for this claim are flat on **both** alternating cuts and the cycle cut throughout the orbit, as verified by the graph cut kernels. Maximize the C2 determinant on this orbit. Its maximum is nonzero by the available global phase. At this point all C2 comparisons hold, and exactly the C1 first-variation and compactness arguments give the 15 gauge equations and the upper-shell bound. Flatness of $0127$ supplies the lower bound. This proves existence of a genuine lifted point $(H,V)$ on the closed shell; no floating-coordinate representative and no invariance of the *selected row equations* under local changes are needed.

The script `gauged_rows_gpt62astra_r2.py` finds five such controls with **pairwise disjoint** full-$W$ failure supersets (sizes 11, 10, 14, 18, 36 in canonical types). Thus any four retained Pauli tests miss one entire failure superset: the four tests have a simultaneous zero **together with all shell, bilinear, gauge and full-C2 constraints**. This bound is weaker in count but stronger in scope than the ungauged packing.

For the graph code `000100010100110110010011011001`, with unsigned twisting Paulis packed locally as $x+4z$ equal to $5,2$ and no cycle interchange, $E$ consists of just these ten types (in the physical cycle order):

```text
01020120  01020210  01021002  01022001  02030230
02030320  02032003  02033002  03030120  03030210
```

They account for **10,128** members of $W$. Therefore the other **289,012** individual Pauli rows, with every non-Pauli constraint of C1 and every C2 comparison, admit a common real zero. `check_gauged_rows_gpt62astra_r2.py` independently reconstructs the literal graph character on all 65,536 words, extracts each stabilizer kernel by four-site translation masks, checks the five disjoint supersets, and regenerates $W$ from the reviewed raw cut enumerator instead of the saved label vector. This is a **positive control only**: the starting graph has a nonflat cut, and a permutation and local unitaries cannot remove all its nonflat cuts. It does not show which of the 10,128 rows fail at a determinant maximum, much less that only those rows need be tested on arbitrary states.

## 7. Exact diagonal relaxation and a dense excluded region

These are necessary conditions for the full system in the original physical basis; they do not depend on sparseness. Write $p_w=|\psi_w|^2$. The full signed orbit census permits 32,640 physical words. Group a word by $b$ (number of transposition pairs with unequal high bits) and $e$ (number with identical full digits); if $b=0$, also keep $c$, the parity of the four coarse high bits. Allowed words have $b=0,2,4$, excluding just $(b,e,c)=(0,4,0)$ among those: the excluded case is precisely the duplicated word with incorrect $T^2$ sign. A $\pi$-fixed word is in the excluded case. When $b>0$ the label $c$ is not used.

**Symmetry of a relaxation, proved.** The diagonal problem imposes nonnegativity, those forbidden words, and a uniform distribution on every four-site projection. It is invariant under permuting the transposition pairs, swapping members of any pair, complementing the high bits on both members of an even number of pairs, and simultaneously flipping both members' low digit conditionally on their high value in any one pair. This group is transitive on each of the 13 classes just defined. In the case $b=0$, even pair flips match any high tuple of the same coarse parity. For $b>0$, any unwanted parity of the high-flip count can be absorbed at a mismatched pair: flipping both its highs and interchanging its members leaves its prescribed high pattern unchanged. Low relabelings then match the digits independently on mismatched highs and up to equal/opposite on matched ones. Although these operations need not preserve the *full twisted state equations*, they preserve the diagonal relaxation. Averaging $p$ therefore gives valid bounds for every actual common zero by convexity; we do **not** assume $p$ was class-constant.

**Computer-assisted exact.** In class $t$, write its scaled mean probability as $u_t/32768$ and its size as $n_t$. Counting all classes in all $70\cdot256$ four-site cells gives 11 distinct rows of an integer matrix $M$ of rank 7 with $Mu=128\mathbf1$. Put $B$ equal to seven independent rows and $N=\mathrm{diag}(n_t)$. `dense_diagonal_gpt62astra_r2.py` solves $Nu=B^{\mathsf T}\eta$, $Bu=128\mathbf1$ exactly, then checks **every** row of $M$ and nonnegativity. For any feasible $u'$, the cross term $(u'-u)^{\mathsf T}Nu$ is zero, so this is the unique minimum of the positive quadratic $u^{\mathsf T}Nu$. Jensen within classes gives the following certificate for all common zeros, with no phase assumption:

$$
\sum_{w}p_w^2\ \ge\ \frac{185}{6029312}
  =\frac{1}{32640}+\frac{71}{1537474560}.
$$

Equivalently the squared Euclidean distance of the probability vector from the distribution uniform on all admissible words is at least $71/1537474560$. Every state in the open probability ball of this squared radius fails a cut. This is a probability-space statement, not an exclusion of all dense states. The 13 rational values in the output attain the bound for the diagonal relaxation. They even lift to a normalized *pure* tensor in the literal sector with all four-site **diagonals** uniform: $\pi$ preserves the classes; on each allowed orbit choose one square root as initial amplitude and propagate by $\psi_{\pi w}=i d(w)\psi_w$, $T|w\rangle=d(w)|\pi w\rangle$. Admissibility is precisely the consistency of this recurrence. Neither cycle unitarity nor off-diagonal marginal flatness is proved for this lift. Separately, §6's actual cycle-flat graph controls include examples with all 70 diagonals flat (see the generator output, which checks both orientations), so diagonal tests alone on the ungauged cycle-flat slice cannot suffice either.

The same class matrix gives the sharp diagonal-relaxation bounds $\max_w p_w\ge (16/15)/32768$ and $\min_{w\ {\rm admissible}}p_w\le (48/49)/32768$: taking a class mean cannot increase the maximum or decrease the minimum. The script checks rational primal and dual LP witnesses against all rows. For an equal-modulus nonzero support of size $256\lambda$, these imply $\lambda\le120$. Also $\lambda$ must be integral (each four-site cell contains $\lambda$ words) and even: the all-zero high fiber contains $2\lambda$ words by §2, all in length-four orbits since a duplicated even coarse word is forbidden. Together with §5, only **even $4\le\lambda\le120$** remain for equal-modulus supports. `index_lattice_gpt62astra_r2.py` is an additional exact congruence screen on all 8,192 word orbits; it found no stronger divisibility condition at the moduli tested. This screen is not needed for the conclusion.

**Computer-assisted exact individual upper bound.** For any target physical word of even high parity, classify measured digits by exact target match, low-only difference with matching high bit, or high mismatch. Let $a,b'$ be counts of the first two outcomes; $8-a-b'$ is even. Four-site flatness fixes
$$
\mathbb E\binom{a}{i}\binom{b'}{j}
=\binom8i\binom{8-i}{j}4^{-i-j}\qquad(i+j\le4).
$$
`parity_overlap_gpt62astra_r2.py` supplies a rational polynomial in these binomial functions that majorizes $\mathbf1_{\{a=8\}}$ on **every** admissible count pair and whose expectation is $71/26880$. It also verifies matching feasible type masses for these moment constraints. Hence $p_w\le71/26880$ (odd-high words already have zero probability), improving $7/2560$ in this adapted basis. The same proof works in any local basis respecting the two eigenspaces of $D$. Sharpness is only for the stated count LP, not the complete sector. Numerical optimizers in these scripts propose candidates; only exact arithmetic enters the bounds.

## 8. Reproduction, scope and exact remaining system

The two certificates needed by `audit512_gpt62astra_r2.py` are `fixed512_gpt62astra_r2.drup` and `cert512_gpt62astra_r2.json`, in this directory. The default audit imports no search script and uses no SAT solver, NumPy or SymPy. To check:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B -S .\audit512_gpt62astra_r2.py
& $py -B -S .\shell_point_gpt62astra_r2.py
& $py -B -S .\check_row_barrier_gpt62astra_r2.py
& $py -B .\check_gauged_rows_gpt62astra_r2.py
& $py -B .\dense_diagonal_gpt62astra_r2.py
& $py -B .\parity_overlap_gpt62astra_r2.py
```

The same-stem `.out` files record the results. For regeneration, `cert512_gpt62astra_r2.py` uses `period2`, `templates`, `opposite`, `rectangle_core` and `joint` with the same suffix; `audit512_gpt62astra_r2.py --emit-rup` regenerates the Boolean proof and then checks it. `phase2` checks the initial phase obstruction and positive coarse control. `fibers`, `incidence` and the bounded `hybrids` screen are exploratory diagnostics, not premises: pair consistency alone was feasible, the initial projected incidence systems had free variables, and an inconclusive hybrid solve is not an UNSAT certificate. No numerical infeasibility verdict is used.

**Open:** an unrestricted solution need not be sparsifiable to 512 words in any of the permitted frames. Its exact remaining system is still C1/C2: a Hermitian centralizer $H$ in 8,177 free real coordinates after the 15 gauges, $V$ in 16,384 real centralizer coordinates, and
$$
\begin{gathered}
V(I-iH)=I+iH,\qquad
\operatorname{tr}((U_0V)^\dagger P(U_0V)Q^{\mathsf T})=0\quad (P\otimes Q\in W,\ |W|=299140),\\
3840/17\le\operatorname{tr}H^2\le65280,\qquad
|\det(I+V)|^2\ge|\det(I+U_0^\dagger g(U_0V))|^2\quad(g\in G).
\end{gathered}
$$
Here the matrix equation has 16,384 real components and the row factors use the C1 basis change. One may add §1's block inequalities and the support restriction on the **reconstructed physical vector**; these concern necessary conditions only. There is no contradiction for the full semialgebraic set here and no L4 whole-sector gap follows.

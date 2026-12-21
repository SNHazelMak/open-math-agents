# C3, round 2: the 512-word branch is impossible; the full shell remains open

**C3 is not proved. No counterexample was found.** Two restricted results:

1. **Computer-assisted exact, independently checked:** no AME vector of literal character $-i$ can have exactly 512 nonzero amplitudes in the physical computational basis. Consequently it would need **at least 516**. No additivity, stabilizer, equal-modulus, phase-alphabet or Pauli-transport hypothesis is used. This is the entire minimum-support branch **in this basis and sector**, not the general 512-word AME problem. The impossibility certificate consists of a checked Boolean refutation, a three-rectangle phase identity and sixteen explicit linear identities modulo 3. Its standalone checker uses only the Python standard library.
2. **Proved:** even for arbitrary support, the two alternating cuts in the ten-orbit candidate $I_0$ force a block-trace bound on $V$ that excludes points on the C1 shell. Section 1 gives a residual bound and a point satisfying the C1 gauge and all C2 comparisons at which it is violated.

The first result uses the **full cut system**, not just $I_0$. Neither result excludes a generic dense solution.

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

## 6. Reproduction, scope and exact remaining system

The two certificates needed by `audit512_gpt62astra_r2.py` are `fixed512_gpt62astra_r2.drup` and `cert512_gpt62astra_r2.json`, in this directory. The default audit imports no search script and uses no SAT solver, NumPy or SymPy. To check:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B -S .\audit512_gpt62astra_r2.py
& $py -B -S .\shell_point_gpt62astra_r2.py
```

The same-stem `.out` files record the results. For regeneration, `cert512_gpt62astra_r2.py` uses `period2`, `templates`, `opposite`, `rectangle_core` and `joint` with the same suffix; `audit512_gpt62astra_r2.py --emit-rup` regenerates the Boolean proof and then checks it. `phase2` checks the initial phase obstruction and positive coarse control. `fibers`, `incidence` and the bounded `hybrids` screen are exploratory diagnostics, not premises: pair consistency alone was feasible, the initial projected incidence systems had free variables, and an inconclusive hybrid solve is not an UNSAT certificate. No numerical optimization or numerical infeasibility result is used.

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

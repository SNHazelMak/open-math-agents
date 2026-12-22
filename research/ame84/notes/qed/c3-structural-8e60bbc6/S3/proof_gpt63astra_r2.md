# S3, round 2 — conditional tensor ranks and a gap above 512

**Status: open.** I have neither a scalar certificate nor a counterexample to S3. I take a different route from the single-alternator test in round 1. Two results:

1. **Proved, including for the independent complex dual in S3.** In each of four specified high-bit fibers, **at least 16 of the 28 two-versus-six low-qubit flattenings have rank at least three**. This holds separately for the ket and the dual. The proof uses rank-two matrix pencils, the character and cut contractions, not positivity. In the formal diagram quotient it reduces S3 to one *bundled* alternating insertion in arbitrary closures (§2.3).
2. **Proved for physical states.** Neither **516 nor 518** nonzero coefficients are possible in the literal basis. More generally, no support size strictly between 512 and 520 is possible. The argument uses the distribution of the degree excess among parity blocks of *every* cut, and one skew-symmetric cut. **Proved with a prior computer-assisted exact input:** combined with the reviewed 512 exclusion, the support must be **at least 520**. This is a restriction on actual AME vectors; the probability argument does not extend to independent complex duals.

No new computation, numerical claim or external classification is used. In particular the second result does not follow by rounding a continuous bound on support. It does not assume equal moduli, a phase alphabet, a stabilizer, or a sparse-support ansatz beyond the cardinalities being excluded.

## 1. Common setup (proved)

Write the cycles in the orders $A=(0,4,2,6)$ and $B=(1,3,7,5)$, with $\pi$ advancing each by one. A physical digit is $2h_i+l_i$ with bits $h_i,l_i$. Use the complex system from `proof_gpt63astra_r1.md`, §3, reviewed in `review_gpt63astra_r1.md`, §3:

$$
TX=-iX,\qquad TY=iY,\qquad
F_S(X)F_S(Y)^{\mathsf T}=I/256\quad (|S|=4).
$$

Here $F_S$ puts $S$ in the rows. In particular $Y$ is not assumed to be $\bar X$. The round-one criterion is that S3 holds iff this system has no complex point. We only use the displayed equations in the conditional-rank argument. They imply $Y^{\mathsf T}X=1$ and the corresponding equations on smaller sets by tracing.

Both arrays vanish at odd $h$ since $T^4=D^{\otimes8}$ acts there as $-1$. Write $X_h,Y_h$ for their eight-low-qubit arrays at a fixed even $h$. Then

$$
Y_h^{\mathsf T}X_h=1/128,\qquad
128\,\operatorname{Tr}_{i^c}(X_hY_h^{\mathsf T})=I_2/2
\quad\text{for every }i. \tag{1}
$$

Indeed the characters $(-1)^{t\cdot h}$ on the even group identify complementary masks $t,t+\mathbf1$. Every nonconstant class has a representative of weight one through four, so the Fourier coefficients of $Y_h^{\mathsf T}X_h$ at all nonconstant classes vanish by the cut equations. The sum is one. Insert any traceless low-qubit matrix at $i$ in this contraction. Now every class has a representative involving at most three of the seven sites outside $i$; thus all Fourier coefficients vanish, including the constant one. Fourier inversion gives (1). This is the bilinear form of the parity-fiber argument in `../../l3-certified-53689d8c/C3/proof_gpt62astra_r2.md`, §2.

## 2. A rank obstruction on four fibers (proved, complex)

Take any $h$ constant on each of $A,B$ separately. There are four choices. The twist on this fiber is a scalar sign times the plain permutation $P_\pi$ on the low qubits. Thus for $x=X_h$ or $Y_h$,

$$
P_\pi x=\lambda x,\qquad \lambda\in\{i,-i\},\qquad P_{\pi^2}x=-x.
$$

By (1), $x$ has rank two at each individual qubit and has a dual $y$ (the other fiber times 128) with $y^{\mathsf T}x=1$ and all one-qubit contractions equal to $I_2/2$. Put an edge $ij$ in a graph on the eight sites if the flattening of $x$ on $ij$ versus the other six sites has rank at most two.

**Claim.** The graph is disconnected. Every component has at most four sites. In particular it has at most $2\binom42=12$ edges.

### 2.1 What connectedness would force

Suppose the graph is connected. No edge has rank one: such an edge factors $x$ as a two-qubit tensor times the rest. Its endpoints each have rank two and every other individual site has rank two, so a flattening on one endpoint and one other site has rank $2\cdot2=4$ by tensor product. The pair would be isolated.

For any edge, its two-dimensional column space in $\mathbb C^2\otimes\mathbb C^2$ is a pencil of $2\times2$ matrices. It cannot consist entirely of singular matrices: two independent rank-one generators would then share a left or right factor (otherwise their sum has rank two), contradicting full one-site ranks. The determinant restricted to the pencil is a nonzero binary quadratic. With distinct projective roots, the two product rays have independent factors on each side, and the plane in local bases is $\langle 00,11\rangle$. With a double root, take the unique product ray to $00$. In a second generator the $11$ coefficient is zero by the double-root condition; both off-diagonal entries must be nonzero by nonsingularity somewhere. Subtract a multiple of $00$ and rescale the bases to get $\langle 00,01+10\rangle$. Here and below bit strings denote product basis tensors; local changes may be invertible, not necessarily unitary, with inverse-transpose changes on the dual.

Grow a connected set $J$ from this edge by adding one adjacent site at a time. In the first case the form is

$$
x=0^J\otimes U+1^J\otimes V,\qquad U,V\ne0 .
$$

For an edge from $i\in J$ to $k\notin J$, the rank on $ik$ is the sum of the single-$k$ ranks of $U,V$: the remaining sites $J\setminus\{i\}$ separate the two row spaces. Each rank must be one, and the two factors at $k$ are independent by the one-site rank. This extends the form to $J\cup\{k\}$. At the end $x$ is a sum of two product tensors with independent local factors at every site.

In the double-root case the inductive form is

$$
x=0^J\otimes U+W_J\otimes V,\qquad
W_J=\sum_{j\in J} 0\cdots 1_j\cdots 0,\qquad V\ne0 .
$$

For the same edge $ik$, rows $i=1$ of the flattening have rank equal to the single-$k$ rank of $V$ and lie in the $0^{J\setminus\{i\}}$ sector. Rows $i=0$ modulo that sector have the same rank in the $W_{J\setminus\{i\}}$ sector, so $V=0_k\otimes V'$ in a suitable basis. Write $U=0_k\otimes U_0+1_k\otimes U_1$. Of the four rows, the $(1,0)$ and $(0,0)$ rows are independent because only the latter has a nonzero $W_{J\setminus\{i\}}$ part. The $(0,1)$ row is $0^{J\setminus\{i\}}\otimes U_1$, so $U_1$ is a multiple of $V'$, nonzero by the rank at $k$. Rescale $1_k$ to extend the form. At the end $x$ is a linear combination of the vacuum and the eight single excitations in suitable bases.

### 2.2 The character rules out both possibilities

In the first case the unordered two product rays of the decomposition are intrinsic. Indeed every two-site column space is the span of the corresponding two products and has just those two product rays. Fixing the choice on one site forces the corresponding choice on each other site via these planes. Therefore $P_\pi$ permutes the two global rays and $P_{\pi^2}$ fixes each. A plain site permutation fixing a product ray fixes the product **vector**: choose the same representative of its local line along each permutation cycle and put the remaining scalar out front. Hence $P_{\pi^2}x=x$, impossible.

In the second case each two-site column space has a unique product ray, the local vacuum product, because the remaining six sites distinguish the vacuum from the one-excitation term. Thus the local vacuum lines are intrinsic and carried along by $\pi$. Choose a common basis on each of the two cycles with first vector spanning that line. This basis change preserves the subspace spanned by the vacuum and single excitations (the new second vector may add a vacuum component). The vacuum coefficient is now zero since $P_\pi$ preserves excitation number and $\lambda\ne1$. Let $N_i$ denote the projector onto the second basis vector along the first on site $i$. Then $\sum_iN_i x=x$, whereas (1) gives

$$
1=y^{\mathsf T}x=\sum_i y^{\mathsf T}N_i x=8/2=4 .
$$

This contradiction uses traces, not an order on complex weights.

Finally the graph is $\pi$-invariant since $x$ is an eigenvector. A component larger than four would be unique and hence invariant, thus a union of four-cycles, necessarily the entire graph. This proves the claim; the edge count follows also from maximum degree three. A search for a complex counterexample can discard any pair with even one of these eight arrays (four fibers times two choices of tensor) having a connected graph of rank-at-most-two pairs.

### 2.3 A formal consequence: reduction to one bundled insertion (proved)

Use just the all-zero high fiber of the ket. For $J=\{0,1\}$ or $\{0,3\}$ define a family $\mathcal B_J$ of formal sums as follows. In any closed diagram mark three distinct kets and place $E_+$ on all 24 outgoing wires of these kets. For $\sigma\in S_3$, permute the three destination ends at site $0$ by $\sigma$, and **by the same $\sigma$** permute the three destination ends at the other site of $J$. Sum with sign $\operatorname{sgn}\sigma$, expanding the projectors into $I,D$. All other wires are arbitrary. Here the sites refer to the **source** ports before rewiring.

Then, with $\mathcal F$ the entire formal diagram space,

$$
\mathcal F=\mathcal R+
\operatorname{span}_{\mathbb Q(i)}(\mathcal B_{\{0,1\}}\cup\mathcal B_{\{0,3\}}).
\tag{2}
$$

In particular, **S3 is equivalent to proving $\mathcal B_{\{0,1\}}\subseteq\mathcal R$**: one type suffices by a symmetry of the relations, explained below. This is not the single-wire S2 relation: the alternating bundle has local dimension four, not two.

**Proof.** Project $X$ to $X_{0^8}$ by $E_+^{\otimes8}$, retaining it as a tensor in the original space. Form its third tensor power and alternate the three copies on the two-site bundle $J$, leaving the six other slots of each copy fixed. Call the resulting covariant $B_J(X)$. Its entries on the plus spaces are precisely the three-row, three-column determinants of the corresponding two-versus-six flattening, up to order of the indices: the three row indices are permuted against the three fixed column indices. Repeated indices give zero. Thus $B_J=0$ iff the rank is at most two. If both covariants vanished at a common point, the graph in §2 would contain the two orbits $A_jB_j$ and $A_jB_{j+1}$ for indices modulo four. Together these are a connected eight-cycle, impossible.

For clarity, the formal passage uses the same invariant argument as `proof_gpt63astra_r1.md`, §3. Append the two covariant equations to the equations of §1. Since the enlarged system has no complex point, its coordinate ideal contains one by the weak Nullstellensatz. All equations are equivariant for the simultaneous $U(2)\times U(2)$ on the sign spaces: in particular the new covariants have 24 primal slots, and the projections and slot permutations commute with the action. Average the finite-degree multiplier identity over this compact group, then polarize separately in $X,Y$. The invariant pairings and kernel proved in the cited §3 apply unchanged to these slots. Specifically, a multiplier for $B_J$ closes its 24 primal slots against dual slots and closes all other ports in primal-dual pairs through $E_\pm$. Consequently its ordinary bra count exceeds its ordinary ket count by three. Composing the incident labels with $E_+$ either gives zero or $E_+$, and expanding the unmarked labels gives exactly sums from $\mathcal B_J$. The old slots give S1, and the discrepancy of polynomially identical diagrams is spanned by S2 and the loop rules. Finite linear elimination descends the expression for $1$ to $\mathbb Q(i)$ as in the cited proof. Taking disjoint union with any diagram preserves all three families of relations and the two bundled families, proving (2).

To see why one type suffices, simultaneously at every ket and bra move each $B$-cycle port forward one step, toggling the edge at each moved endpoint arriving at site 1. This invertible diagram operation preserves $\mathcal R$. In S1 sewing the two endpoints of each straight edge move together and the toggles cancel, both there and through any splice. In S1 rotation the operation commutes with the vertex turn because it is the inverse port action of the $B$ half of that turn, which acts independently of $A$. For S2, $DE_\varepsilon=\varepsilon E_\varepsilon$ means the toggles on marked endpoints give a common sign independent of the matching; other labels are simply changed. The operation maps the entire $\{0,1\}$ bundled family onto the $\{0,3\}$ family, since all projected endpoints absorb $D$ without a sign. Thus inclusion of the first family implies inclusion of the second and (2) yields S3. Conversely $1\in\mathcal R$ implies $\mathcal F=\mathcal R$ by disjoint union. This is a reduction, **not** proof that the bundled insertion vanishes in arbitrary closures.

## 3. Degree excess of a cut (proved, physical)

From here take $Y=\bar X$ and set $p_w=256|X_w|^2$. A row or column of $16F_S(X)$ has total squared mass one. Every individual mass is at most $7/10$. For completeness, fix $w$ and let $N$ count digit agreements with $w$ under the probability law $|X|^2$. From the four-site marginals $\mathbb E(N)_{\underline j}=(8)_{\underline j}/4^j$ for $j\le4$. On integers $0,\ldots,8$, $N(N-1)(N-3)(N-4)/1120$ majorizes $\mathbf1_{N=8}$. Its numerator is $(N)_{\underline4}-2(N)_{\underline3}+2(N)_{\underline2}$, giving probability at most $7/2560$ as in `../../../aletheia/necessary-conditions/draft_2.md`, Theorem 2.

Every row and column thus has degree at least two in the bipartite support graph. Call a row or column **heavy** if its degree exceeds two. Call a nonzero word **small** if $p_w<3/10$. A small word meets a heavy row **and** a heavy column in every cut, since a degree-two line gives mass at least $1-7/10$ to each entry.

### 3.1 Small-excess unitary blocks

Consider a square unitary of even order with all degrees at least two. Define its excess as the number of nonzeros minus twice its order, equivalently the sum over rows (or columns) of degree minus two.

**Block lemma.** Positive excess is at least four. At excess four, apart from $2\times2$ full components, the support consists of either

* two $3\times3$ components, each missing exactly one entry; or
* one $4\times4$ component with twelve entries. If $R,C$ are its heavy row and column counts, then $R+C\ge6$; equality requires $\{R,C\}=\{2,4\}$.

**Proof.** Connected components are square unitaries after ordering, since rows supported on a column set are orthonormal there, and conversely. Two rows cannot share exactly one neighbor, and similarly for columns. In a component of order $n>2$, a degree-two row meets two columns with identical supports by row orthogonality. Both columns are heavy, since otherwise two orthonormal columns on the same two rows saturate those rows and split off a full $2\times2$. Distinct degree-two rows meet disjoint column pairs, since sharing both would likewise split off a $2\times2$. These statements also hold transposed.

Write $r,c$ for the numbers of degree-two rows and columns in this component and $f$ for its excess. Then

$$
2r\le n-c,\qquad 2c\le n-r,\qquad
n-r,\ n-c\le f .
$$

In particular $n\le f+\lfloor f/2\rfloor$. For $f\le4$ this leaves $n\le6$. To exclude $n\ge5$ note the following: if a degree-two row meets two degree-three columns and their two other common rows both have degree three, these three rows form a $3\times3$ component. Indeed the other two rows restrict on the two columns to nonzero multiples of the same vector orthogonal to the first row. Their third entries must therefore be in the same column to cancel the inner product. The three rows then saturate the three columns.

For $n=6$ the inequalities force $r=c=2$ and all heavy degrees three, so the preceding observation applies. For $n=5$ we have $1\le r,c\le2$ and not both two. If $r=c=1$, all heavy degrees are three and the observation again applies. Otherwise transpose so $r=2,c=1$. The two degree-two rows split the four heavy columns into two twin pairs, all degree three. The three heavy rows have degrees $4,3,3$. Each of these rows meets both or neither of each twin pair, so the degree-four row meets both pairs and the degree-three rows each meet one pair and the sole degree-two column. They must meet different pairs by the column degrees. This gives a forbidden one-column intersection.

For $n=4$, if $f\le3$ then $r,c\ge1$, hence $r=c=1$ by the inequalities. All heavy degrees are three, again impossible. For $f=4$, $r+c\le2$; the option $r=c=1$ has a degree-four column and a degree-two row. That row must meet the degree-four column and a twin, but there is only one degree-four column. Thus $R+C=8-r-c\ge6$ with equality as stated. For $n=3$ only $r=c=0$ or $r=c=1$ is possible: a degree-two row forces the third column to miss that row, hence to have degree two, and conversely. These give $f=3,2$ respectively. A lone order-three component cannot leave an even order partitioned into order-two components. This proves the lemma. $\square$

In a $3\times3$ component missing one entry, the heavy-by-heavy $2\times2$ submatrix has determinant zero: its complementary cofactor is a zero entry of the inverse up to a nonzero factor, by unitarity. Its four masses sum to one, since the two heavy rows have mass two and the degree-two column takes one of that. In particular at least one of these four entries is small.

### 3.2 Concentration of the excess in high fibers

Let $n_h$ be the number of words in each even high fiber. By (1) the fiber mass in the $p$ scale is two, and each low-bit value at each site has mass one in it. The individual cap forces at least two words per value; thus $b_h=n_h-4\ge0$. Write $e=\sum_h b_h=|\operatorname{supp}X|-512$.

For a fixed four-set $S$ and high restriction $a$ on $S$, the sum of row-degree excesses over the sixteen rows with that high restriction is

$$
\sum_{h|_S=a} n_h-32=\sum_{h|_S=a} b_h, \tag{3}
$$

since eight even high strings extend $a$. The analogous formula holds on the column side. The unitary splits into two parity blocks, each of order 128, because row and column high parities must agree. Each block has excess zero or at least four by the block lemma.

Assume $0<e<8$. On every cut all excess is in a single parity block. Thus any two $h,h'$ with positive $b$ satisfy $\sum_{i\in S}(h_i+h'_i)=0\bmod2$ for every four-set $S$. Comparing four-sets differing by one site shows $h+h'$ is constant. So there are at most two exceptional high strings, and if two, they are complementary.

The support and the $b$'s are invariant under $\pi$. If an exceptional $h$ is $\pi$-fixed, it is constant on each cycle and so is its complement. A word in such a fiber cannot be fixed by $\pi^2$: the sign of $T^2$ there is $+1$ (two destination sites per cycle), but the eigenvalue is $-1$. Thus the words come in fours and each exceptional $b_h$ is divisible by four. Otherwise the only possibility is $\pi h=\bar h=h+\mathbf1$, where the bar on **bit strings** means bitwise complement. Here both cycles alternate, so the $T^2$ sign is again $+1$ (one high one per cycle among the two destinations). Each fiber has words in $\pi^2$-pairs, and the two exceptional $b$'s coincide and are even. In either case $e$ is divisible by four. Hence only $e=4$ remains:

* one constant-on-cycles fiber with eight words; or
* two alternating complementary fibers with six words each.

## 4. Excluding the eight-word case (proved, physical)

Let $h$ be the unique exceptional high string. By (3), any entry at a heavy row and heavy column has high string $h$, so all such entries together have mass at most two. In the two order-three components of the block lemma there are eight such entries. In the order-four case their mass is at least $R+C-4$: start with the $R$ heavy rows and remove at most $4-C$ units from the other columns. Thus $R+C=6$, with two heavy lines on one side and four on the other. The two heavy lines have degree four each (excess four), again giving eight heavy-by-heavy entries.

Consequently on **every** cut all eight words in this fiber are heavy-by-heavy, and there are at most four distinct projections of them onto the row sites. This is impossible: starting with no sites, whenever fewer than five projection classes occur, two of the eight distinct words agree on the current sites but differ on some other site. Add that site to increase the number of classes. At most four sites suffice to reach five classes; pad to four if necessary.

## 5. Excluding the two six-word fibers (proved, physical)

Write $h,\bar h$ for the two exceptional strings. For every cut, the total row excess at each of their two different high restrictions is two, with no other heavy rows; likewise for columns.

### 5.1 If a small entry exists

By (3) a small word must project on every four-set to the restriction of $h$ or $\bar h$. It therefore belongs to one of those two fibers: otherwise take a four-set containing both a site agreeing with $h$ and one disagreeing. Its orbit consists of two words in each fiber, all small and of the same mass $t<3/10$.

Choose a cut with one site from each transposition of $\pi^2$ on the row side, with the column sites in their paired order. Each of the two exceptional high strings is constant on these transpositions. A word and its $\pi^2$ mate are distinct and have distinct row and column projections, since their projections are exchanged. Thus our four small words occupy four distinct heavy rows and four distinct heavy columns. All have degree three. The row and column index sets of heavy lines coincide. The high parity of each such index is even since the four transposition highs have two ones.

The support in this parity block is symmetric with zero diagonal. Indeed $\pi^2$ transposes the flattening and the twist is diagonal, so the support is symmetric. On a diagonal word the $T^2$ sign is the product of the four row signs (one destination from each transposition), namely $+1$ in this parity block; the eigenvalue is $-1$. This is the support consequence of the skew block in `../../l3-certified-53689d8c/C3/proof_claudeopus55_r1.md`, §4.

If the exceptional component has order four, it is the whole heavy-by-heavy square with just its diagonal missing. Its two rows of high restriction $h|_S$ have all four entries into the two columns of restriction $\bar h|_{S^c}$. These are all four words of the ordinary high fiber $k=(h|_S,\bar h|_{S^c})$, since $k$ is even and different from $h,\bar h$. They have mass two in total, saturating the two rows despite the additional nonzero small entries. Impossible.

Otherwise there are two order-three components. On the four heavy indices the symmetric zero-diagonal support has degree two (one other neighbor in each row is a degree-two column). It is therefore an undirected four-cycle. The two small undirected edges join the two $h$ indices and the two $\bar h$ indices respectively. Each order-three component has a full heavy $2\times2$ square and its two rows and columns are disjoint as **index sets** because the diagonal vanishes. The four small directed entries are a perfect matching on the heavy rows and columns, so each square contains two, in opposite corners. They cannot be reversals of each other by that disjointness. Hence the other two corners cross between high restrictions, and are not small. The determinant-zero property would equate $t^2$ to the product of two masses each at least $3/10$, a contradiction.

### 5.2 If no small entry exists

Each six-word fiber splits three versus three at every low bit, since four entries of mass at least $3/10$ exceed one. Every ordinary four-word fiber splits two versus two. Fix any cut $S$. Within the rows with high restriction $h|_S$, at each $i\in S$ and either fixed low value, the row excess sums to

$$
3+7\cdot2-8\cdot2=1.
$$

Indeed there are eight even high extensions, just one exceptional, and eight rows for the chosen bit. So there are two degree-three rows with complementary low labels and no other heavy rows at this high restriction. The same holds at $\bar h$ and for columns. The order-three components are impossible since each would have a small entry. Thus the heavy lines form the single order-four component with one missing entry in each row and column. Every nonzero there has mass at most $1-2(3/10)=2/5$.

Consider its $2\times2$ rectangle from high $h|_S$ to $\bar h|_{S^c}$. It has at least two entries. It cannot have four: these would exhaust the crossed ordinary fiber $k$, of mass two, but have total mass at most $8/5$. It cannot have three either. In three corners the two row labels are complementary in low bits, as are the two column labels. The fourth word of $k$ must balance **every** low bit two versus two, forcing exactly the missing corner. Thus it has two entries. Both missing positions for the $h$ rows are in this crossed rectangle, so the same-high $h$ rectangle is full.

For every cut the six low strings in fiber $h$ therefore contain two words differing exactly on $S$: take the two complementary rows of that full rectangle in the same column. Six words have at most $\binom62=15$ distinct pairwise difference masks, not the 70 required. This finishes the proof.

## 6. Scope and remaining gap

**Proved:** the preceding argument eliminates all positive excess below eight from first principles. The bound also holds after repeated on-site unitary changes commuting with $D$ separately on the cycles, since they preserve all hypotheses. **Prior computer-assisted exact input:** the exclusion at zero excess is `../../l3-certified-53689d8c/C3/proof_gpt62astra_r2.md`, §§2–5, with its independent `review_gpt62astra_r2.md`; combining it with §§3–5 here gives the lower bound 520. No replay of that separate certificate is claimed.

The rank condition in §2 uses the complex equations and therefore constrains even a non-Hermitian refutation of S3. It does not force a connected rank graph. The support argument needs probabilities and does not rule out larger supports. I have not excluded arbitrary complex pairs or physical vectors, and in particular have not proved $1\in\mathcal R$.

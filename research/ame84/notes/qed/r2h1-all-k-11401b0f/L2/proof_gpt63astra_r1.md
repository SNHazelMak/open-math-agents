# L2 — One dyadic labelling for all cuts

**Proved (pure mathematics).** No computation, numerical inference, or small-multiplicity exclusion is used. The target is the matched-rectangle clause of [the API step `OpenQuantumProblem35.ame_8_4_open.R2.H1`](https://lefttosolve.com/api/problems/OpenQuantumProblem35.ame_8_4_open), [`def H1` in the Lean reduction](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean). The proof uses a minor of least 2-adic valuation in place of computing Smith form.

## Statement

Let $Q=\{0,1,2,3\}$ and let $\varnothing\ne C\subseteq Q^8$ be four-balanced: every assignment on any four sites has exactly $k$ extensions in $C$. Thus $N=|C|=256k$, $k>0$. Set

$$
M=2^{N-24},\qquad H=M/2,\qquad T=\mathbb Z/M\mathbb Z.
$$

In an oriented cut, write $x(a,b)$ for the word with row assignment $a$ on the four row sites and column assignment $b$ on the other four. For $a\ne a'$ put

$$
B(a,a')=\{b:x(a,b),x(a',b)\in C\},\qquad
w_b=e_{x(a,b)}-e_{x(a',b)}
$$

where $e_x$ is the basis element of the free abelian group $F=\mathbb Z^{Q^8}$. The dependence on the cut and the rows is implicit. The following conditions are equivalent:

1. **Matched rectangles.** There is one subgroup $L\le F$ and one homomorphism $g:L\to\mathbb Z/2\mathbb Z$ such that for every site ordering and every distinct row pair there exists a permutation $\sigma$ of all columns preserving $B(a,a')$ setwise, with
   $w_b-w_{\sigma b}\in L$ and $g(w_b-w_{\sigma b})=1$ for every $b\in B(a,a')$.
2. **Antipodal counts.** Choose in advance either orientation of each of the $\binom84/2=35$ cuts. There exists one labelling $z:C\to T$ such that in each chosen orientation and for each distinct row pair, the histogram

   $$
   h(t)=\#\{b\in B(a,a'):z_{x(a,b)}-z_{x(a',b)}=t\}
   $$

   satisfies $h(t)=h(t+H)$ for every $t\in T$.

Ordering the sites within either side merely reindexes the assignments on that side. Reversing a row pair negates its differences, which preserves the test since $-H=H$ in $T$.

## From matched rectangles to labels

Fix the permutations in (1). Form an integer matrix $R$ with columns indexed by $C$ and rows all the prescribed $w_b-w_{\sigma b}$, across all cuts and row pairs, for common columns only. Each row is supported on $C$ by preservation of the common columns, so its restriction loses no information. Identify $\mathbb Z^C$ with its zero extension in $F$. The integer row span $\Lambda$ of $R$ lies in $L$, and the map

$$
\phi:\Lambda\longrightarrow T,\qquad \phi(v)=H g(v)
$$

is additive, using $0\mapsto0,\ 1\mapsto H$ from $\mathbb Z/2\mathbb Z$ to $T$. Each row maps to $H$. No common column can be fixed by its permutation, since $g(0)=0$. Thus each row has entries of magnitude one in four distinct positions, zeros elsewhere, and Euclidean norm two.

**Rank bound.** The constant function and each function of any one site on $C$ are in the right kernel of $R$: at a row site the contributions cancel between the two columns, and at a column site they cancel between the two rows. An assignment on $j=1,2$ sites has $k4^{4-j}$ extensions, by summing over the missing sites in a four-set. Hence each site's space of real functions with letter sum zero restricts injectively to a three-dimensional space on $C$, orthogonal to the constants. Two such spaces for distinct sites are orthogonal since their inner products are $k4^2$ times the product of the two letter sums. This gives $1+8\cdot3=25$ independent kernel directions. Therefore

$$
r=\operatorname{rank}_{\mathbb Q} R=\operatorname{rank}_{\mathbb R}R\le N-25,
$$

where the ranks agree by the nonzero-minor criterion.

**Extension at the stated modulus.** We show there is $z\in T^C$ with $v\cdot z=\phi(v)$ for every $v\in\Lambda$. This does not presume any extension of $g$ to $F$ modulo two. If $r=0$, take $z=0$. Otherwise choose a nonzero $r$-minor $D=\det A$ of $R$ minimizing $s=v_2(D)$, the exponent of two dividing $D$. Write $u_1,\ldots,u_r$ for the selected full rows, and $J$ for the ordered list of selected columns, so $A$ has rows $u_i|_J$. Orthogonalizing the rows of $A$ leaves absolute determinant unchanged and gives mutually orthogonal rows of lengths at most two. Their product of lengths is $|D|$, hence

$$
2^s\le |D|\le 2^r,\qquad s\le r\le N-25.
$$

In particular $2^s$ divides $H$. Write $D=2^s q$ with $q$ odd. Set $z$ to zero off $J$ and, as a column vector on $J$, set

$$
z_J=(H/2^s)\,q^{-1}\operatorname{adj}(A)\mathbf 1\pmod M
$$

where $\mathbf 1$ is the all-ones column and $q^{-1}$ exists modulo $M$. The identity $A\operatorname{adj}(A)=DI$ gives $u_i\cdot z=H=\phi(u_i)$ for every selected row.

For any row $v$ of $R$, the $u_i$ are a rational basis of the row space. Restricting its expansion to $J$ and using determinant multilinearity gives

$$
Dv=\sum_{i=1}^r D_i u_i,\qquad
D_i=\det(A\text{ with row }i\text{ replaced by }v|_J).
$$

Every $D_i$ is zero or, up to sign, an $r$-minor of $R$, so $2^s$ divides every $D_i$ by minimality. Dividing this **integer vector identity** by $2^s$ gives $qv=\sum_i (D_i/2^s)u_i$ in $\Lambda$. Applying both $\phi$ and dot product with $z$ gives $q(\phi(v)-v\cdot z)=0$ in $T$. Since $q$ is odd, the two values agree. This proves the extension on every generator and hence on $\Lambda$.

Now $w_b\cdot z-w_{\sigma b}\cdot z=H$, so $\sigma$ bijects the bin at $t$ with the bin at $t+H$ (its inverse also shifts by $H$). This proves (2), even in both orientations.

## From labels to all the matched rectangles

**Dyadic cancellation.** For $\zeta=\exp(2\pi i/M)$ and any integer histogram $h$ on $T$,

$$
\sum_{t=0}^{M-1}h(t)\zeta^t
=\sum_{t=0}^{H-1}\bigl(h(t)-h(t+H)\bigr)\zeta^t.
$$

This sum vanishes exactly when every displayed difference is zero. Indeed $\zeta^H=-1$, and $X^H+1$ is irreducible over $\mathbb Q$. To see this, shift $X\mapsto X+1$. The shifted polynomial is monic, equals $X^H$ modulo two by repeated squaring, and has constant coefficient two. Any nontrivial monic factorization over $\mathbb Q$ would be integral: multiply each factor by the least positive integer clearing its denominators. If a prime divided either multiplier, the resulting product would vanish modulo that prime, although neither factor could vanish modulo it by minimality and monicity. This contradicts the absence of zero divisors over a field. Now both positive-degree monic integral factors would reduce to positive powers of $X$ modulo two. Their constant terms would both be even, contradicting the constant coefficient two. Thus the minimal polynomial of $\zeta$ has degree $H$, whereas the right-hand sum evaluates a polynomial of degree less than $H$.

**Transposing a cut.** Given (2), in a chosen orientation form the $256\times256$ matrix $P$ with entry $\zeta^{z_{x(a,b)}}$ on $C$ and zero elsewhere. The off-diagonal entries of $PP^*$ vanish by the histogram identity, and the diagonal entries are $k$ by balance. Since $PP^*=kI$ and $k>0$, the square matrix $P$ has inverse $P^*/k$, giving $P^*P=kI$. The opposite orientation uses $P^{\mathsf T}$ up to reindexing; its row Gram matrix is $(P^*P)^{\mathsf T}=kI$. Applying dyadic cancellation to each of its off-diagonal entries proves the missing histogram equalities with the **same labels**. This covers every site permutation in (1).

**Permutations and common character.** For each cut and distinct row pair, and each $0\le t<H$, choose a bijection from the bin at $t$ to the bin at $t+H$. Swap each matched pair of columns and fix every column outside $B(a,a')$. These disjoint transpositions define a permutation satisfying the membership biconditional, including when $B(a,a')$ is empty. Extend $z$ by zero off $C$ and define $f:F\to T$ by dot product with this extension. For every required rectangle,

$$
f(w_b-w_{\sigma b})=H,
$$

since both signs of $H$ agree in $T$. Take $L=f^{-1}(\{0,H\})$ and $g$ the restriction of $f$ to $L$ followed by the additive isomorphism $\{0,H\}\to\mathbb Z/2\mathbb Z$ sending $H$ to one. This single pair works for all permutations simultaneously, proving (1).

The equivalence is for each fixed four-balanced support. It neither decides whether such a labelling exists on full support nor rules out proper supports.

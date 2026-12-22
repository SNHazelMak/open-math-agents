# S2 — Alternating three projected wires

**Proved.** The relation in [the structural plan, S2](../plan.md) holds for every tensor, before using any flatness or character equation. In fact the two choices of sign give **all** universal linear relations on this three-wire insertion with labels $I,D$, before contracting it with its surroundings. Both statements below are elementary proofs; no computation or external theorem is needed. They do not establish S3 or C3.

## The contraction identity (proved)

Let $H=\mathbb C^4$ with basis indexed by $0,1,2,3$, and let $D=\operatorname{diag}(1,1,-1,-1)$. Fix one $\varepsilon\in\{+1,-1\}$ for all three wires. Then $E_\varepsilon=(I+\varepsilon D)/2$ is the diagonal projector onto the span of the first two basis vectors for $+1$, or the last two for $-1$. In particular it has rank two.

Remove three distinct identity wires $u_j\to v_j$, $1\le j\le3$, retaining their ordered source and destination ports. For $\sigma\in S_3$ and $b\in\{0,1\}^3$ write $C_{\sigma,b}$ for the evaluation after inserting $u_j\to v_{\sigma(j)}$ with label $D^{b_j}$. Thus the label is indexed by **source**; every unmarked part is fixed. The claimed identity, expanded in the diagram alphabet, is

$$
\boxed{\displaystyle
\frac18\sum_{\sigma\in S_3}\sum_{b\in\{0,1\}^3}
  \operatorname{sgn}(\sigma)\,\varepsilon^{b_1+b_2+b_3}\,C_{\sigma,b}=0.}
$$

Fix the six exposed indices $x_j$ at $u_j$ and $y_k$ at $v_k$. The remaining contraction gives a coefficient $B(x,y)$ independent of $\sigma,b$: it is the sum over all other indices of the vertex entries and unmarked edge factors. It need not factor across the ports, even if several belong to the same vertex. At these fixed indices the marked factor on the left is

$$
\sum_{\sigma\in S_3}\operatorname{sgn}(\sigma)
  \prod_{j=1}^3 (E_\varepsilon)_{y_{\sigma(j)},x_j}
=\det\!\left[(E_\varepsilon)_{y_k,x_j}\right]_{k,j=1}^3.
$$

Indeed each sum over $b_j$ replaces $D^{b_j}$ by $(I+\varepsilon D)/2$ including its share of the prefactor, and the determinant expansion assigns column $j$ to row $\sigma(j)$. The displayed matrix is obtained by selecting rows and columns of $E_\varepsilon$, possibly with repetitions. Equivalently it is $Y^{\mathsf T}E_\varepsilon X$, where $X,Y$ have columns the standard basis vectors indexed by $x_j,y_k$, respectively. Its rank is at most two, so its determinant vanishes **for each** $x,y$. Multiplying by $B(x,y)$ and summing proves the identity. The 48 summands are counted with multiplicity even when some closed diagrams coincide.

## Sharpness on the open wires (proved)

Consider the 48 formal insertions above as maps $H^{\otimes3}\to H^{\otimes3}$, with no surrounding network. Instead of the eight label triples $D^{b_j}$ for each permutation, use the triples $E_{a_j}$ for $a\in\{+1,-1\}^3$. This change of formal basis is invertible because $I=E_++E_-$ and $D=E_+-E_-$. Denote the new maps by $M_{\sigma,a}$: they project each source $j$ by $E_{a_j}$ and send it to destination $\sigma(j)$.

Suppose $\sum_{\sigma,a}c_{\sigma,a}M_{\sigma,a}=0$. On a basis input with $D$-eigenvalue pattern $a$, only the six terms with that pattern survive.

* If $a$ has both signs, choose three distinct basis indices of the prescribed signs. This is possible since neither sign occurs more than twice. The six outputs are distinct basis vectors, so every $c_{\sigma,a}=0$ for this pattern.
* If $a$ is constant, choose any transposition $\tau$ of two sources. Give those two sources the same basis index and the third the other index of that sign. Exactly the permutations $\sigma$ and $\sigma\tau$ give the output of $\sigma$, because the only source permutations fixing the input are $1,\tau$. Thus $c_{\sigma\tau,a}=-c_{\sigma,a}$ for every $\sigma$ and every transposition $\tau$. Transpositions generate $S_3$, so $c_{\sigma,a}=\operatorname{sgn}(\sigma)c_{1,a}$.

For each constant pattern the alternating coefficients do give the zero map by the pointwise determinant argument. The two formal relations are independent because their patterns are disjoint in the projector basis. Thus the kernel has dimension exactly two, also over $\mathbb Q(i)$. Further cancellations after sewing can depend on the surrounding tensors; the open-wire statement makes no claim about those.

# S1 — Flat-cut sewing and literal twisted rotation

**Status: proved, conditional on the C3 hypotheses.** Both identities hold as tensor equalities, hence inside any larger contraction. No computation or external result is needed. This proves S1 of the [structural plan](../plan.md), not the exclusion C3.

Let $J=\{0,\ldots,7\}$, $\mathcal H=(\mathbb C^4)^{\otimes J}$ and $\psi\in\mathcal H$ be a unit vector with all 35 balanced cuts flat. Assume

$$
T\psi=\mu\psi,\qquad \mu=-i,\qquad
T=D_0D_1P_\pi,\qquad D=\operatorname{diag}(1,1,-1,-1),
\qquad \pi=(0\,4\,2\,6)(1\,3\,7\,5).
$$

Here $P_\pi$ moves content from $t$ to $\pi(t)$; the two gates act **after** this move. A ket vertex has entries $\psi_x$, a bra vertex $\overline{\psi_y}$, and a wire from ket digit $x_s$ to bra digit $y_t$ contributes $(D^a)_{y_t,x_s}$ for $a\in\{0,1\}$. Each port is used once. All interior digits are summed without normalization.

## 1. Sewing (proved)

Take any $A\subseteq J$ with $k=|A|\ge4$, and put $B=J\setminus A$. For $b,c$ digit strings on $B$, contract just the identity wires joining the two copies of each $s\in A$. The open tensor is

$$
\sum_{a\in\{0,1,2,3\}^A}
  \psi_{(a,b)}\,\overline{\psi_{(a,c)}}
= (\rho_B)_{b,c}
= 4^{k-8}\prod_{s\in B}\delta_{b_s,c_s}.
\tag{1}
$$

The subscript $(a,b)$ places digits at their physical labels, not necessarily in contiguous groups. The first equality is the partial trace of $|\psi\rangle\langle\psi|$. For the second, choose any four-set $C\supseteq B$. Flatness gives $\rho_C=I_C/4^4$ even if only its opposite side was tested: for a pure vector the square coefficient matrix on that split, multiplied by $16$, has orthonormal rows and hence orthonormal columns. Tracing out $C\setminus B$ multiplies the identity on $B$ by $4^{4-|B|}/4^4=4^{k-8}$. For $k=8$ the empty product is $1$ and (1) is normalization.

Each remaining delta joins the incoming wire at the deleted bra port to the outgoing wire at the deleted ket port of the same label. This substitution is valid before contracting **any** remaining wires, including additional edges between these very vertices: equality (1) holds for each assignment of their unsummed endpoints. Following a splice path composes its matrices by ordinary matrix multiplication, since each intermediate digit is summed once. Thus its label is $D$ raised to the sum of the edge exponents modulo two. A closed path gives the trace of the same product, namely $4$ for even parity and $0$ for odd parity. There is just one overall factor $4^{k-8}$ per deleted pair, in addition to these loop values.

## 2. Rotation (proved)

Write $Z_S=\prod_{s\in S}D_s$ and $H=\{0,1\}$. Since $P_\pi Z_S P_\pi^{-1}=Z_{\pi(S)}$, moving the permutations to the right in $(Z_HP_\pi)^r$ gives

$$
T^r=\left(\prod_{j=0}^{r-1}Z_{\pi^j(H)}\right)P_\pi^r,\qquad
e_r(s)=\sum_{j=0}^{r-1}\mathbf 1_{s\in\pi^j(H)}\pmod 2 .
$$

This includes $r=0$. Each cycle meets $H$ once, so $T^4=D^{\otimes 8}$ and $T^8=I$; it suffices to use $0\le r<8$. At old output indices $x$ the transformed ket is

$$
(T^r\psi)_x
=\sum_z\psi_z\prod_{s\in J}
   (D^{e_r(s)})_{x_s,z_{\pi^{-r}(s)}} .
\tag{2}
$$

For an old wire of exponent $a$ from port $s$ to a bra digit $y$, summing $x_s$ in (2) against $(D^a)_{y,x_s}$ leaves $(D^{a+e_r(s)})_{y,z_{\pi^{-r}(s)}}$. Thus substituting $T^r\psi$ is exactly the simultaneous reattachment of every old port $s$ to $\pi^{-r}(s)$ with its edge exponent toggled by $e_r(s)$, evaluated at the **old** port. For a bra, use $\overline{T^r\psi}$: the matrices are real and the incoming wire gives $(D^{e_r(s)})^{\mathsf T}D^a=D^{e_r(s)+a}$, so the identical reattachment applies.

If $F$ is evaluation and $R_v^r$ denotes this rewiring at vertex $v$, multilinearity in the vertex entries now gives

$$
F(R_v^r G)=
\begin{cases}
(-i)^r F(G) & v\text{ a ket},\\
i^r F(G) & v\text{ a bra}.
\end{cases}
$$

The bra operation is $\langle\psi|(T^r)^\dagger$, not $\langle\psi|T^r$. No invariance under independent rotations of the two cycles is assumed.

**Combined rewrite (proved).** If rotating one vertex of $G$ makes $k\ge4$ identity matches and $G'$ is the spliced diagram with loops retained, then

$$
F(G)=\chi_v^{-r}4^{k-8}F(G'),\qquad
\chi_{\rm ket}=-i,\quad \chi_{\rm bra}=i .
$$

Indeed the rotated value equals both $\chi_v^r F(G)$ and the right side of the sewing rule. The inverse phase here is necessary when reducing the *original* diagram rather than evaluating its rotation.

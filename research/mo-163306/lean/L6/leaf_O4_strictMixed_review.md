# L6 review — `leaf_O4_strictMixed`

**Verdict: minor, as a partial split only.** Lemma A is proved. The
restricted screen's 40 conditional exclusions also follow by hand, below.
The leaf is **open**. Proposition B is valid as feasibility of the displayed
finite relaxation, not as a general impossibility theorem about proof
methods. Delete the sentence claiming every surviving tuple has nonzero
$\bar\Pi$.

## Mechanical screen (before the proof audit)

There is no L6 GAP file for this leaf. I ran all three supplied Python files:

* `split_model.py`: 48 survivors.
* `split_model3.py`: in order $z=y_p,y_q,y_p+y_q,z\notin Y$, both
  injectivity and the final test give $8,8,0,32$.
* `split_model_pi0.py`: $0,0,0,8$. The **unrestricted** script itself
  returns $\bar\Pi=0$ as its selected assignment eight times. Its printout
  shows only samples of the assignments, not a full list. Adding the two
  omitted first-layer noncontainment checks and requiring
  $P2_Y\le Q_Y$ still leaves all 48 in the unrestricted relaxation.

I independently composed automorphisms on $C_8^2\times C_2^2$, with the
last factors for $u$ and an independent central involution. I used the
specified first differences on the two order-eight generators, zero
unspecified central corrections, and $t(u)=u+z$. All 768 direction tests
(256 parameter choices times three) gave the stated square and commutator
maps, and the same injectivity counts.

I also tested the general line formulas in GAP 4.16.1 on normal abelian
supplements $B$ with $P/N$ elementary of order four and $\Phi(P)$ abelian.
I used all nonabelian groups of orders 16 and 32, then indices congruent
to 1 modulo 23 at 64 and modulo 137 at 128. For each of 22,812 lines I
formed the actual first differences with every element of $N$ and compared
the six subgroup expansions below, using $[\Phi(N),b]$ and $[N',b]$
before specializing. No failures; $K,Q,\gamma_3$ grew on 576, 552, 552
lines respectively. These are controls, not examples of the leaf.

## Hypotheses and exact action (§§0–2)

The residual list matches `CASETREE.md` L5 and the L5 review §5. The
statement in `Skeleton.lean` does not itself give the split model. One
needs the full row $a=e$, $k=8$, then $a=k$, both doubling ranks two,
and the split pencil with both off-diagonal entries one. The references
to L5 §0 and §4 should be to **§1 and §5**, including “Additional
exclusions.” The relevant standing facts are in the L4b review §§2,4
and the L5 review §§3.2–3.3. Their external inputs here are Case 2,
r6 and c2 H2.5 (minimum witness), c4 H2.1, and r2 Lemma 10/F13.
These are accepted in `aletheia/CONTEXT.md`. No prohibited citation is
needed; in particular this is not the unverified r13 order-8192 O4
argument or the rejected L4b square assertion.

Here $T=T_0$, $[T_0,P]\le R$, $2T_0\le R$, $R$ elementary central,
$[B,P]\le T_0$, and $\Phi(P)$ abelian. Thus doubling gives an additive
section modulo $R$, and the three first differences factor modulo $R$
through $B/T$. Doubling them determines the actions on $\tilde p,\tilde q$
exactly. In particular the $u$ corrections survive only when acted on
by $t$, giving $z\ne0$; arbitrary $R$ corrections disappear.

Write $A=\left(\begin{smallmatrix}a_1&1\\1&d_1\end{smallmatrix}\right)$,
$O$ for the swap, and $L_i$ for the two complementary coordinate
projectors. The squares of $g,h$ induce zero differences since
$L_i+L_i^2=0$, as does their commutator since the projectors commute.
The two cross discrepancies are
$d(AL_i+L_iA)e+\sigma_i(e)z=dOe+\sigma_i(e)z$; a central involutory
output removes the commutator sign and conjugation factors. Neither map
can vanish identically since $dO$ has rank two. Both acting elements
belong to $\Phi(J)\cap D\le XC_0=X\langle w\rangle$ (they centralize
$T_0$), so the differences are both $Z$ and $\sigma_g=\sigma_h$.
Similarly $2\alpha+\alpha^2$ gives
$d(A+A^2)e+\sigma_t(e)z$ with $A+A^2=1+(1+a_1+d_1)O$.

For injectivity, $w\in W-R$ is moved by every exterior line. Each of
$t^2,t^2[g,t]\in\Phi(J)-D$ is outside $M$ and cannot centralize $B$
since $C_P(B)=H$. Its kernel on $B$ contains $T$. If the kernel had
index two, pairing it with $\langle H,x\rangle$ for the acting element
$x$ would attain the ambient maximum or exceed it. Equality makes the
kernel a CD member projecting to exactly one line, forbidden by c4 H2.1.
This rechecks the crucial L5 injectivity argument.

**Lemma A.** There is an even shorter check. At $e=(1,1)$, if
$z=y_p+y_q$ then $Z(e)$ and $\Delta(e)$ are both multiples of $z$.
Both must be nonzero, so they coincide, contrary to injectivity of
$\Delta+Z$. The draft's determinant calculation is also correct.

## Line rules and scope of Proposition B (§3)

Put $E'_b=\langle[b,n]:n\in N\rangle$, $E_b=E'_b+\langle2b\rangle$
in $T_0$. For $G=N\langle b\rangle$, the elementary/abelian quotient
tests give $\Phi(G)=\Phi(N)E_b$ and $G'=N'E'_b$ (the first-difference
subgroup is stable by the commutator product identity). Since $\Phi(P)$
is abelian and $B$ centralizes both extras, expansion gives

$$
\begin{aligned}
Q(G)&=Q(N)[\Phi(N),b][E_b,N],&
K(G)&=K(N)(2E_b),\\
\gamma_3(G)&=\gamma_3(N)[N',b][E'_b,N],&
\Phi(G')&=\Phi(N')(2E'_b).
\end{aligned}
$$

Indeed $N=FJ$, $F$ acts trivially on $B$, and the action of $J$ is
generated by $g,h,t,w$ since $X$ acts trivially. The last generator
acts by a central difference killing $T_0$, hence commutes with the
others and has square acting trivially. The computed maps therefore give
$[N',b]=\langle Zb\rangle$ and $[\Phi(N),b]=\langle Zb,\Delta b\rangle$.
The first-layer comparisons use $Z(G)=R$ and
$\widetilde N=(N'R\cap T_0)/R$, not an unspecified projection of $N'$.
In fact $E'_bR=E_bR$ because $D_gb+D_hb=2b\bmod R$; each projects onto
all of $E$ by the two projectors and the off-diagonal entries of $A$.
Thus the displayed example works (take $P2_Y=K_Y$ as well).

What is certified is that each tuple passes **these particular order
and noncontainment tests** for some abstract subspaces. It does not
follow that no combination of the invariants and F13 can work. The
search does not model the actual kernel values, their transport by
$M\simeq N$, or all joint restrictions. For instance L5 (S) implies
$\dim\bar\Pi\le1$: intersect $A_0(W\cap\Phi(N))$ with $T_0\le H$,
use $A_0\le H,\ W\cap H=R$, and multiply the resulting bound modulo
$R$ by the index in (S). That bound is not part of the search.
Moreover F13 permits a **different** intrinsic rule on the lines
than on the kernels; merely ruling out equality to the same $N$-value
does not test this. For $\Phi(G)Z(G)$ and $G'Z(G)$ the actual kernel
centre is $W$, not $R$. Do not infer a statement about all possible
descents, or a group realization, from the screen.

## Conditional refinement and residuals (§4)

Even $\widetilde N=0$ suffices for the eight-tuple restriction, so in
particular $\bar\Pi=0$ suffices. In that case $|G'R|$ compares the
dimensions of $E'_bR/R$ directly. On $p,q$ they are respectively
$2+s_1,2+s_2$ for $\sigma_g=(s_1,s_2)$: the inactive projector gives
the pure $u$ component and the other two vectors project to a basis.
Thus $s_1=s_2$. On $p+q$ the projector images are now pure $p,q$,
so the dimension is $2+(t_1+t_2\bmod 2)$. Also $Z(p+q)=y_p+y_q$,
so $\Delta(p+q)$ cannot be in its span. This forces $t_1\ne t_2$
and then $s_1=s_2=1$. For $z=y_p$ or $y_q$ this kills one column
of $Z$; Lemma A excludes their sum. This leaves precisely the eight
screened possibilities outside $Y$, with $a_1,d_1$ unrestricted by
these tests. No general vanishing of either subspace was proved.

Conversely, the other 40 tuples require
$\widetilde N=\bar\Pi$ of dimension one by (S), and **$W\le\Phi(N)$**.
Indeed otherwise $W\cap\Phi(N)\le R$, so $A_0(W\cap\Phi(N))\le H$
but $D_*=\Phi(N)\cap D$ contains $[g,t]\notin H$ by the nonzero
action. Formula (S) forces index two, $A_0\cap T_0\le R$ and
$D_*\cap H=A_0(W\cap\Phi(N))$, giving $\bar\Pi=0$ after all.

Thus at split $a=8$ only $z=y_p+y_q$ is unconditionally removed;
the axis and outside cases stay open subject to the conditional cut.
Split $a>8$, field $a>8$ with $z\notin Y$, the L5 residuals of ranks
$(0,0),(1,1),(2,1)$, `fullLarge` and `partial` all remain open.

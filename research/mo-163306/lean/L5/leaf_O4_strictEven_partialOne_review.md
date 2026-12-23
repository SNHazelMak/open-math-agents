# Review: L5 `leaf_O4_strictEven_partialOne`

**Verdict: MAJOR.** The unsplit leaf is not closed. One new sub-cell is
fully proved: **aLarge with $Q$ cyclic**. The draft's other headline
exclusions are not proved. Do not mark `leaf_O4_strictEven_partialOne`
closed in `Skeleton.lean` (it is still `sorry` at line 12432). The four
L4b residuals remain open, with `aLarge` narrowed by removing cyclic $Q$.

## Mechanical screen

I reran all thirteen accompanying scripts. Each exited 0 with no `Error`
or `FAIL` line. Reported counts match this run:

| Script | This run |
|---|---|
| `check.g` | augmentation 10434 (88 nonzero), line checks 2709, powers 910, stable 206, cyclic-drop 74, cyclic-image 3 |
| `actions.g` | small pencils 381496 (36 moving), cuts 12, line-centre checks 9, pencils 300 |
| `transport.g` | involution identities 623, even-support 416, central-extension and fixed-kernel 4203 each, moving 1172 |
| `epsilon.g` | tests 883, moving 94, fixed 2016, forbidden 0 |
| `phi.g` | eligible 126, strict 37, nontrivial double Frattini 18 |
| `cyclic_max.g` | through $\|Q\|=32$: tests 46, transitive 36, exceptional 10; terminal controls 2 |
| `half.g` | through order 64: strict 40, meets 52, disjoint 0, fixed 46; affine control 6 ordered pairs |
| `binary.g` | eligible 26, rank-one squares 544, sandwiches 110 |
| `ranks.g` | pencils 53 (31 strict), roots 144; unitriangular moving squares 22, all with a rank-two root |
| `lifts.g` | cosets 848, with involutions 64; high 16/0/0 and low 42 at exponents 4/8/16 |
| `plane.g` | eligible 48, one $c$ 32, both 16, joint 56 |
| `uniform.g` | product tests 201240 (48224 moving), moving-action exclusions 160 |
| `select.g` | coset tests 2464, selected 72, $D_8$ moving selections 8; low-rank 127, intersections 1092, moving obstructions 1176 |

These are local algebraic controls, not witnesses and not a check of the
global descent. They support the identities they actually encode (affine
expansion, collection at exponent 4, Frattini formulae, plane-intersection
linear algebra). They do not repair the gaps below.

A direct commutator check, not a witness: if $N=YS$, $[C,Y]\le f(I)$,
$[C,S]\le I$, $Y$ centralizes $f(I)$ and $S$ centralizes $I$, the identity
$[c,ys]=[c,s][c,y]^s$ lands in the product $I\cdot f(I)$, not in
$I\cap f(I)$. Take $I=\langle u,z\rangle$, $f(I)=\langle v,z\rangle$,
$[c,y]=v$, $[c,t]=u$, with $u,v,z$ central of order 2 and $t$ centralizing
$v$. Then $[c,yt]=uv\notin\langle z\rangle$. So the boundary step in §3.1
is false as written.

## Citation and standing-fact audit

The §1 setup matches the L4b-accepted index and centralizer facts, and it
correctly avoids the false identification $P/C\cong M/IW$. For $a=1$ the
draft uses $N/C\cong Q$. Cited sources are CASETREE F3, F8–F13, F15–F16,
the reviewed L2/L3 O4 setup, and the L4b `partialOne` review. No
do-not-cite item is used. In particular the argument does not use c4 CJ1,
the H2.10 closing remark, c3 H8.4, c3 C8, c1 H4.3/H1.4, the r12 steps,
the class-3 part of r8 Theorem 21, raw-square lift-independence, or
$C_P(M)=Z(M)$.

$C_P(B)=B$ and $C_P(I)=BC$ are the singleton-CD conclusions already
accepted in the L4b review, not the forbidden ambient formula.
$[B,M]\not\le U$ may be cited from the accepted L3 strictEven §3. The
draft's direct Frattini comparison is too compressed to replace that
citation. Lemma C (equal exterior involution counts) is not used; the §3
positivity count is a different argument and is not that lemma.

The descent rule in §1 is the right one: a nontrivial common subgroup of
$D$, normal in $P$, with $f(J)=J$ and the same intrinsic value on every
line. An $f$-image is not enough. This is the correction already recorded
in the L4b review.

## Valid closed branch

**aLarge and $Q$ cyclic is impossible.**

Assume $a>1$ and $Q=\langle t\,BC\rangle$ cyclic, $t\in N$ odd. Faithfulness
and $C_P(I)=BC$ give $C_I(t)=R$ and $C_I(t^2)=U$. The rule
$F_j(X)=\langle x\in X:(T^{2^j}-1)^2=0\text{ on }K_X\rangle$ is intrinsic.
Qualifying elements are closed under powers. No odd element of $N$ qualifies
at $j=0$: $(g-1)I\le R$ and $2R=0$ give $g^2=1$ on $I$, contradicting
faithfulness and $|Q|\ge4$. At the last level before an odd qualifier,
$F_j(N)=DC$.

If any line subgroup were larger than $G_v\cap K$, some qualifying element
would be odd (a generating set inside $G_v\cap K$ cannot generate a larger
subgroup). An odd power brings its image to $t\,BC$, of the form $b_vt c_v$
with $b_v\in B_v-T$. On the abelian group $C$, conjugation by $bt$ is
$(1+D_b)S$ with $D_b^2=0$, $D_b$ additive in $b$, and every word with two
$D$-factors zero. Hence
$\Delta(b)=(\mathrm{ad}(bt)^{2^j}-1)^2$ is constant plus additive in $b$,
with no characteristic-2 hypothesis. The three line values zero force
$\Delta$ zero on $T$, producing an odd qualifier in $N$. Thus
$F_j(G_v)=G_v\cap K$.

Transport of centres then gives
$Z(F_j(M))=C_I(t^4)$, $Z(F_j(N))=UW$, $Z(F_j(G_v))=U$, with the first
elementary of index 2 over $U$. On that elementary group $t$ acts trivially
on the quotient by $U$, so
$[Z(F_j(M)),M]=[Z(F_j(N)),N]=[Z(F_j(G_v)),G_v]=\langle z\rangle$.
This is one and the same subgroup of $D$, not merely an $f$-image. Descent
applies. The same argument covers $n=2$.

The more general cut at the end of §2 is also proved under its stated
hypotheses: $Q/H$ is Klein and $[I^H,M]\ne\langle z\rangle$. It is a
constraint inside noncyclic $Q$, not a further closure.

## Proved constraints that do not close a residual

These may be reused. None of them yields `False` on a whole L4b row.

* **Half-weight, $a>1$.** $[I:I^L]\ge|L|$ for every $L\le Q$, because
  $2a[I:I^L]>a|L|$ and both indices are powers of 2. Tight subgroups are
  closed under join and intersection. If $a\lambda_0^2>n$, the unique
  largest half member in each group is the preimage of $\Lambda_0$ or
  $\Lambda$, the odd cut applies unless $\lambda_0=n$, and therefore
  $[I:U]=n$. Since $\lambda_0\ge1$, this includes every case $a>n$.
* **Given $[I:U]=2$, §3.2 shows $I$ is elementary.** The omitted identity
  $[c,b]^2=[c^2,b]$ is immediate once $C^2\le U=Z(M)$. The rank-one analysis
  is correct: the two nonzero homomorphisms cannot both vanish off $BC_0$,
  while every square lies in $B$. Squaring the five centres then descends
  by $I^2$. In particular $n=2$ and $a>2$ force $I$ elementary. This does
  not cover $a=n=2$.
* **Stable-action test at $a=1$, when $\phi(S)=S$.** The actions of $S_M$
  and $S_N$ on $I$ coincide, so the commutator subgroup is the same on both
  sides and $f(J)=J$. In beta every nontrivial verbal subgroup defined by
  words trivial on $C_2$ contains $\xi$. Thus $\xi\notin\Phi(Q)$ forces $Q$
  elementary, and $\xi\notin Q'$ forces $Q$ abelian. This does not kill
  elementary $Q$. The power cut $[B^{2^j}:I^{2^j}]=2$ for $2^j<m$, and the
  conclusion that beta acts faithfully on $\Omega_1(I)$, are proved. In
  beta, $m>2$.

## Incomplete headline claims

### Cyclic $Q$ and cyclic $Q_0$ at $a=1$ (§4)

The chain
$J\le f([A,V_M])=f([A,(\Phi(V))_N])\le f(J)$
does not identify the two actions. For cyclic $V$ one has $\phi(V)=\Phi(V)$,
but $\phi(\Phi(V))=\Phi(\Phi(V))$, not $\Phi(V)$. The written inclusions give
at best an $f$-image, which the draft's own descent paragraph, and the L4b
review, refuse. Nonvanishing of $J$ is plausible; equality $f(J)=J$ is not
proved. Therefore cyclic $Q$ is not excluded in `aOne_alpha_eps0`,
`aOne_alpha_eps1`, or `aOne_beta`, and cyclic $Q_0$ is not excluded at
$a=1$. The Frattini deduction "cyclic $Q_0$ forces cyclic $Q$" is idle
until that cut is repaired.

### Cyclic $Q_0$ for $a>1$ (§2.1)

If $g$ is a shear, faithfulness does give $n=2$ and $(g-1)^2I=0$. The
further claim $2I\le U$ does not follow from the shear. If $g$ is not a
shear, the odd cut requires every line image to equal $L$. The argument
has just forced those images to be $Q$, not $L$, and then asserts
$[I^{g^2}:I^t]=2$ "independently of the line images" with no derivation.
The terminal $n=4$ contradiction depends on that index. So "cyclic $Q_0$
only if $n=2$" is not proved. The GAP terminal control on $C_4^2$ checks
the last arithmetic step only.

### $a\ge n$ forces $[I:U]=n$ (§3.1 boundary)

The subcase where the largest half member of $N$ contains $CT$ is a
correct application of the odd cut. The complementary subcase
$Y\cap CT=C$ concludes $[C,N]\le I\cap f(I)=R$. As the local product
above shows, the commutator lies in $I\cdot f(I)$, not in the
intersection. Repairing the action on $C/I$ does not move the $Y$-factor
into $I$. Thus $a=n$, including $a=n=2$ with $\lambda_0=1$, stays open,
and "whenever $n=2$, $I$ is elementary" is not proved for all $a\ge2$.

### Elementary $Q$ at $a=1$ (§5.1)

Monotonicity of $\Phi$ and $\Psi=\Phi\circ\Phi$ is real, and
$\Phi(G)=\Phi(N)[N,b]$ can be repaired from the power cut. The load-bearing
identification
$\Phi(Q_0)=\phi(\Phi(Q))=\Phi(Q)$,
and the claim that $\Phi(N)$ and $\Phi(D)$ have the same image in $Q$,
are not justified. $\phi$ kills $\xi\in Q_0$, so it is not the identity on
$Q_0$. Elementary $Q$ is not excluded in beta, nor in either alpha row
with $m>2$. The stable-action test does not exclude it either.

### Alpha1, abelian $Q$, and $m=4$ (§§5.2–5.5)

The epsilon character and the formula $y_i^x=y_i[w,b_i]^{\epsilon(x)}$ are
the L4b normal form and may be used. The sentence "$[L':A']=2$ by
$|A'|=|Q'|$" is not justified, so "every abelian $Q$ in alpha1" is not
proved from §5.2.

$\Pi\cap J=1$ in §5.3 does not use §5.1. The rank conclusions that follow
the sentence "$\xi\in\Phi(Q)$ by §5.1" do.

In §5.4 the collection $(b's)^4=b'^4 s^4$ is correct: the commutator is
central of order 2 and the binomial coefficient at $k=4$ is even. The
inference from one such involution to $B^4\le S_N^4$ is not written. The
involution in the $b_1$ coset contributes only the identity. Until a
generator of $B^4/I^4$ is exhibited, $m=4$ is not proved.

§5.5's alpha1 sentence needs that shear to act nontrivially on the barred
planes. If $\bar z_i=0$ the shear is trivial there, and the fixed-line
comparison does not start. The distinctness of the three lines in dimension
one is asserted rather than derived. The selector and binary test after
that sentence do not reach a contradiction in beta or alpha0. So alpha1 is
not excluded for $m>2$, and not excluded at $m=2$.

## Residuals

| Sub-cell | Status |
|---|---|
| `aLarge_Q_cyclic` | **Closed.** §2. |
| `aLarge_Q_noncyclic` | Open. Cyclic $Q_0$ is not reduced to $n=2$. $[I:U]=n$ is proved for $a>n$ and for $a\lambda_0^2>n$, not for the boundary $a=n$. $I$ elementary is proved when $[I:U]=2$, hence when $n=2$ and $a>2$, not when $a=2$ and $\lambda_0=1$. |
| `aOne_alpha_eps0` | Open. Cyclic $Q$ and cyclic $Q_0$ remain. Elementary $Q$ is not excluded. The stable and power tests stand as constraints. |
| `aOne_alpha_eps1` | Open. Same cyclic gap. Abelian $Q$ and the $m>2$ exclusion are not proved. $\epsilon$ itself is available. |
| `aOne_beta` | Open. Faithfulness on $\Omega_1(I)$, $m>2$, and the verbal-subgroup constraint stand. $m=4$, $\xi\in\Phi(Q)$, and the ban on cyclic verbal subgroups of order $\ge4$ do not. |

§6's table is a list of necessary conditions, not a set of closures. It
overstates those conditions wherever it depends on §§2.1, 3.1 (boundary),
4, 5.1, 5.2 and 5.4–5.5. The refusal to transfer the argument to
`partialLarge` is correct: the opposite top there need not act by
square-zero operators. No other leaf is closed.

`Skeleton.lean` must keep this leaf `sorry`. Encoding the one closed
sub-cell is optional and is not claimed by the draft as a Lean split.

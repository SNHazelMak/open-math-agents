# Ltw2 (round 21, leaf L_twist, PROOF direction, cycle 2) — revised

Status: **correct**. Parts (1)–(3) are proved theorems. Part (4) is a
computational obstruction to monotonicity of inner order, not an exclusion of
twisted cycles.

## Notation

- $P$ is a finite group, $Z=Z(P)$, $Z_2=Z_2(P)$,
  $B=\operatorname{Aut}(P)$, and $\operatorname{Inn}=\operatorname{Inn}(P)\cong P/Z$.
- $A$ is a finite abelian group, $m=\exp A$, and
  $M=\operatorname{Hom}(A,Z)$, written additively.
- $B$ acts on $M$ by postcomposition, $b\cdot\varphi=b\circ\varphi$, and
  $F_A(P)=M\rtimes B$.
- $M^B$ is the fixed submodule.
- $W=Z(B)\cap C_B(M)$. Thus $W$ consists of automorphisms central **in
  $B$** which fix every element of $Z[m]$; “central automorphism” is not used
  for this subgroup.
- $Y=(Z_2/Z)^B$.

A *twisted orbit* is a periodic sequence $P_0,\ldots,P_{n-1}$ of finite groups,
with $P_{i+1}\cong F_{A_i}(P_i)$ for nontrivial finite abelian groups $A_i$
which may vary with $i$ and indices read modulo $n$. A *twisted 2-orbit* is a
twisted orbit all of whose $P_i$ are 2-groups.

## Claim

**(1) Centre and inner size of $F_A(P)$.**

$$
Z(F_A(P))=M^B\times W.
$$

Moreover

$$
W\cap\operatorname{Inn}
 =Z(B)\cap\operatorname{Inn}(P)
 \cong Y
$$

and

$$
\frac{|\operatorname{Inn}F_A(P)|}{|\operatorname{Inn}P|}
 =
 |M:M^B|\,
 \frac{|B:\operatorname{Inn}(P)W|}{|Y|}.
 \tag{1}
$$

**(2) Budget identity on twisted orbits.** With all data in (1) formed from
$P_i$ and $A_i$,

$$
\sum_{i=0}^{n-1}\log _2|Y_i|
=
\sum_{i=0}^{n-1}
\left(
 \log _2|M_i:M_i^{B_i}|+
 \log _2|B_i:\operatorname{Inn}(P_i)W_i|
\right).
\tag{2}
$$

**(3) Necessary condition for twisted 2-orbits.** In a twisted 2-orbit every
$B_i$ is a 2-group. If $P_i$ is nonabelian, then $|Y_i|\ge2$. Every positive
contribution on the left of (2) is therefore paid by one or both of

* $M_i^{B_i}\ne M_i$, equivalently $B_i$ moves some element of
  $Z(P_i)[\exp A_i']$ for a cyclic factor $A_i'$ of $A_i$; or
* $B_i\ne\operatorname{Inn}(P_i)W_i$, equivalently some outer automorphism
  class is not represented by an element of $W_i$.

An abelian member can occur only in the constant orbit of $1$, or in the
constant $C_2$ orbit when every relevant 2-part $A_{i,2}$ has rank one.
Consequently every nonconstant twisted 2-orbit is entirely nonabelian and

$$
n\le
\sum_i\left(
 \log _2|M_i:M_i^{B_i}|+
 \log _2|B_i:\operatorname{Inn}(P_i)W_i|
\right)
\le
\sum_i\log _2|Z_2(P_i):Z(P_i)|.
\tag{3}
$$

**(4) Inner order need not be monotone.** Put

$$
v(P,A)=\log _2\frac{|\operatorname{Inn}F_A(P)|}{|\operatorname{Inn}P|}.
$$

It can be negative:

* $v(\operatorname{SmallGroup}(16,8),C_2)=-1$.
* $v(\operatorname{SmallGroup}(128,j),A)=-1$ for $j=62,70$ and
  $A\in\{C_2,C_2^2\}$.
* $v(\operatorname{SmallGroup}(128,68),A)=0$ for these two twists.

For the order-128 negative and zero examples, $B$ is a 2-group,
$E=\exp Z(P)=4$, and $\exp W=4$, while $\exp A=2$, hence $E>\exp A$ and
$\exp W=E$.
Thus these examples satisfy the local restrictions from U1 for the fixed
nontrivial 2-group twists $C_2$ and $C_2^2$. U1 itself is a theorem about
one fixed abelian 2-group twist, not about the arbitrary varying twists
allowed in (1)–(3).

Among nonabelian 2-groups $P$ with $|P|\le64$, 2-group $B$,
$A\in\{C_2,C_4,C_2^2,C_8\}$, $E>\exp A$, and $\exp W=E$, there are exactly
four qualifying pairs:

$$
(64,28),(64,30)\quad\text{with}\quad A=C_2,C_2^2,
$$

and all four have $v(P,A)=1$. Hence inner order, equivalently $|P:Z(P)|$,
is not monotone in either direction under these filters. No conclusion
about other possible invariants or about monotonicity on an actual twisted
cycle follows.

## Proof

### (1) Centre

Write elements of $F=F_A(P)$ as pairs $(\varphi,b)$, with

$$
(\varphi,b)(\psi,c)=(\varphi+b\circ\psi,bc).
$$

Commutation with every $(\psi,1)$ is equivalent to
$b\circ\psi=\psi$ for every $\psi\in M$, hence to $b\in C_B(M)$.
Commutation with every $(0,c)$ is equivalent to
$c\circ\varphi=\varphi$ and $bc=cb$ for every $c\in B$, hence to
$\varphi\in M^B$ and $b\in Z(B)$. These two families generate $F$, proving
the centre formula. Therefore

$$
|F:Z(F)|=|M:M^B|\,|B:W|.
\tag{4}
$$

Every inner automorphism fixes $Z$ pointwise, so
$\operatorname{Inn}\le C_B(M)$ and hence
$W\cap\operatorname{Inn}=Z(B)\cap\operatorname{Inn}$.
If $b\in B$, then $bc_gb^{-1}=c_{b(g)}$. Thus $c_g\in Z(B)$ exactly when
$b(g)g^{-1}\in Z$ for every $b\in B$. Under
$\operatorname{Inn}\cong P/Z$, this identifies
$Z(B)\cap\operatorname{Inn}$ with $(P/Z)^B$.
Every fixed coset is fixed by all inner automorphisms, so it is central in
$P/Z$ and therefore lies in $Z_2/Z$. This proves the displayed isomorphism
with $Y$.

Consequently

$$
|\operatorname{Inn}W|
 =\frac{|\operatorname{Inn}|\,|W|}{|Y|}
$$

and

$$
|B:W|
 =|B:\operatorname{Inn}W|
  \frac{|\operatorname{Inn}|}{|Y|}.
$$

Combining this with (4) gives (1).

### (2) Telescoping

Inner order is an isomorphism invariant. Applying (1) at edge $i$ gives

$$
\frac{|\operatorname{Inn}P_{i+1}|}{|\operatorname{Inn}P_i|}
 =
 |M_i:M_i^{B_i}|\,
 \frac{|B_i:\operatorname{Inn}(P_i)W_i|}{|Y_i|}.
$$

Multiplication around the orbit telescopes to $1$. Taking base-two logarithms
gives (2), and no hypothesis that the twists $A_i$ are equal is used.

### (3) 2-group consequences

Since $P_{i+1}\cong M_i\rtimes B_i$ is a 2-group, $B_i$ is a 2-group. If
$P_i$ is nonabelian, then $Z_2(P_i)>Z(P_i)$: otherwise its upper central
series would terminate at a proper subgroup. Thus $Z_2/Z$ is a nontrivial
2-group. The orbit-counting formula for the action of the 2-group $B_i$
shows that the number of fixed points is congruent to $|Z_2/Z|$ modulo two;
it is therefore even, and the identity is fixed. Hence $|Y_i|\ge2$.

The decomposition of $A_i$ into cyclic factors gives

$$
M_i\cong\bigoplus_j Z(P_i)[\exp A_{i,j}]
$$

diagonally as a $B_i$-module. Thus $M_i^{B_i}\ne M_i$ exactly when $B_i$
moves an element of one of the indicated torsion subgroups.
The other index is greater than one exactly when
$B_i\ne\operatorname{Inn}(P_i)W_i$.

It remains to justify the abelian-members statement without assuming a
fixed twist. Replace each $A_i$ by its Sylow 2-subgroup $A_{i,2}$; this does
not change $\operatorname{Hom}(A_i,Z(P_i))$. For any finite 2-group $X$, the
standard displacement argument for elements of $Z(\operatorname{Aut}X)$
shows that the exponent of $Z(F_{A_i}(X))$ never exceeds $\exp Z(X)$, and is
strictly smaller when $X$ is abelian of exponent at least four. For
completeness, the first factor $M^{B}$ has exponent at most $\exp Z(X)$.
For $b\in Z(B)$ commutation with inner automorphisms gives a homomorphism
$f:X\to Z(X)$ such that $b(x)=xf(x)$. The values on central elements make
$f$ kill $Z(X)[2]$. If $\exp f(X)$ divides $2^j$, repeated use of

$$
b^2(x)=x\,f(x)^2f(f(x))
$$

shows that the displacement of $b^{2^j}$ is trivial. Thus the second
centre factor has exponent at most $\exp Z(X)$. If $X$ is abelian of exponent
$2^e\ge4$, then $X[2]\le\ker f$, so $\exp f(X)$ divides $2^{e-1}$; also
inversion, which belongs to $B$, forces the elements of $M^B$ to have order
at most two. Hence both factors of $Z(F_{A_i}(X))$ have exponent at most
$2^{e-1}$, giving the strict decrease.

On a periodic orbit the central exponent cannot strictly decrease, so an
abelian member has exponent two. It therefore has the form $C_2^r$. Its
automorphism group is a subgroup of the following member of the orbit, so
it must be a 2-group. Since $\operatorname{GL}(r,2)$ has an element of order
three for $r\ge2$, either $r=0$ or $r=1$. The trivial group is absorbing.
From $C_2$,

$$
F_{A_i}(C_2)\cong C_2^{\,\dim_{\mathbf F_2} A_{i,2}/2A_{i,2}},
$$

so periodicity forces rank zero to feed into the constant trivial orbit or
rank one at every relevant step, giving the constant $C_2$ orbit. Rank at
least two is impossible because the successor has the non-2-group
$\operatorname{GL}(r,2)$ as its automorphism group. This supplies the
varying-twist extension of the g20 Ltc argument.

Thus every nonconstant twisted 2-orbit is nonabelian and each $|Y_i|\ge2$.
The full equality (2) gives (3), and the upper bound follows from
$Y_i\le Z_2(P_i)/Z(P_i)$.  ∎

### (4) Computation

The stated values follow by direct application of (1). In particular the
negative values show only that $|\operatorname{Inn}P|=|P:Z(P)|$ may
decrease across an $F_A$ edge, while the values at orders 16 and 64 show
that it may also increase. The U1 hypotheses do not promote these local
examples into actual orbit exclusions.

## Computational checks

All scripts and outputs are in this directory.

* `Ltw2_check3.g` → `Ltw2_check3.out`: **PASS**. It verifies (1), the centre
  formula, and $|Y|$ for all 14 combinations of
  $P\in\{(16,8),(64,28),(64,30),(128,45),(128,62),(128,68),(128,70)\}$ and
  $A\in\{C_2,C_2^2\}$.
* `Ltw2_check1a.g` and `Ltw2_check1b.g` completed. The second processed all
  2,062 order-128 groups and records the negative values without the
  cycle-local filters.
* `Ltw2_check2a.g`, `Ltw2_check2b.g`, and `Ltw2_check2c.g` completed. Orders
  through 64 give exactly the four qualifying pairs listed in (4). The
  complete order-128 run processes 2,062 groups and finds 44 qualifying
  pairs: 36 occur through ID 132 and eight more at IDs 841, 846, 897, and
  898. The negative pairs are exactly $(128,62)$ and $(128,70)$ with
  $A=C_2,C_2^2$; $(128,68)$ gives equality for both twists.
* `Ltw2_s1_screen.g` → `Ltw2_s1_screen.out`: **SCREEN PASS**. It checks 252
  small edges, the four bounded pairs, and the four large negative edges.
* The independent `python -B Ltw2_ver1.py` rerun passed. It independently
  reproduced all 14 explicit cases and the four qualifying bounded pairs.
  A fresh GAP rerun was not launched because 14 GAP processes were already
  active on the shared machine.

The stale “partial through ID 132” wording is therefore removed.

## Relevance

The conservation law (2) replaces the proposed monotonicity heuristic by an
exact cyclic budget. Every nonconstant twisted 2-orbit must spend an amount
at least $n$ in moved central torsion or in outer automorphisms not
represented by $W$. The local negative and zero inner-order edges show only
that inner order cannot by itself be the monotone invariant: a refinement
must use additional structure or genuine cyclic restrictions.

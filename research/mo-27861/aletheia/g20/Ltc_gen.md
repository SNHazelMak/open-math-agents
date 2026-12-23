# Ltc — The abelian part of the requested twisted maps is inert

## Claim

For a finite abelian \(2\)-group \(A\) and a finite \(2\)-group \(P\), put
\[
F_A(P):=\operatorname{Hom}(A,Z(P))\rtimes\operatorname{Aut}(P),
\]
with the postcomposition action of \(\operatorname{Aut}(P)\).  A
**periodic \(F_A\)-orbit** means a finite sequence \((P_i)\), cyclically
indexed, such that every \(P_i\) is a finite \(2\)-group and
\(P_{i+1}\cong F_A(P_i)\).

For
\[
 A\in\{C_2,\ C_4,\ C_2\times C_2,\ C_8\},
\]
the only periodic \(F_A\)-orbits consisting entirely of abelian groups are
the constant orbit \(C_2\) for the three cyclic twists \(C_2,C_4,C_8\).
There is no such orbit for \(A=C_2\times C_2\).

More precisely, if \(P\) is an abelian \(2\)-group and
\(\operatorname{Aut}(P)\) is a \(2\)-group, then
\[
 |F_A(P)|\le |P|
\]
can occur, for the four displayed \(A\), only in the following cases:

| \(A\) | nonincreasing abelian \(P\) | \(F_A(P)\) |
|---|---|---|
| \(C_2\) | every cyclic \(2\)-group \(C_{2^m}\) | \(C_2\) if \(m=1\); otherwise
\(C_2\times\operatorname{Aut}(C_{2^m})\), an abelian group with a repeated
\(C_2\) invariant factor |
| \(C_4\) | \(C_2\) | \(C_2\) |
| \(C_8\) | \(C_2\) | \(C_2\) |
| \(C_2\times C_2\) | none | — |

In all rows the displayed cases have equality, not strict decrease.  In the
first row the exceptional \(C_2\) at \(m=1\) is fixed, while for \(m\ge2\)
the next automorphism group is not a \(2\)-group.  Consequently neither a
nonconstant abelian periodic orbit nor an all-abelian
\(2\)-cycle exists for these four twists.

## Proof

Write the invariant-factor decomposition of an abelian \(2\)-group in the
form
\[
 P\cong\prod_{j=1}^r C_{2^{a_j}},
 \qquad a_1\ge a_2\ge\cdots\ge a_r\ge1.
\]

First, \(\operatorname{Aut}P\) is a \(2\)-group exactly when the \(a_j\)'s
are pairwise distinct.  If two exponents are equal, the corresponding
two cyclic factors form a direct factor \(C_{2^a}^2\), and the integral
matrix
\[
 \begin{pmatrix}0&1\\-1&-1\end{pmatrix}
\]
on that factor, extended by the identity elsewhere, is an automorphism of
order three.  Conversely, if all exponents are distinct, reduction modulo
two is triangular with unit diagonal entries; hence its image is a
\(2\)-group.  The kernel of reduction is also a \(2\)-group.  Thus the
whole automorphism group is a \(2\)-group.

Assume now that \(a_1>a_2>\cdots>a_r\).  Count the automorphisms
matrix-wise.  The diagonal blocks contribute
\[
 \prod_j\varphi(2^{a_j})=2^{\sum_j(a_j-1)} .
\]
For \(i\ne j\), the corresponding off-diagonal block is a homomorphism
between the two cyclic factors and has \(2^{\min(a_i,a_j)}\) choices.
Since reduction modulo two is triangular, all these entries may be chosen
independently.  Therefore
\[
\begin{aligned}
|\operatorname{Aut}P|
 &=2^{\sum_j(a_j-1)+2\sum_{1\le i<j\le r}a_j} \\
 &=|P|\,2^{-r+2\sum_{j=2}^r (j-1)a_j}.
 \tag{1}
\end{aligned}
\]
For \(r=1\), this says \(|\operatorname{Aut}C_{2^m}|=2^{m-1}\).  For
\(r\ge2\), the distinct positive exponents satisfy \(a_2\ge r-1\), so
\[
 -r+2\sum_{j=2}^r (j-1)a_j\ \ge\ -r+2a_2\ \ge\ r-2\ge0.
\]
Hence
\[
 r\ge2\quad\Longrightarrow\quad |\operatorname{Aut}P|\ge |P|.
 \tag{2}
\]

Because \(P\) is abelian, \(Z(P)=P\).  If \(A\) is cyclic of exponent
\(2^a\), then
\[
|\operatorname{Hom}(A,P)|=
   \prod_j 2^{\min(a,a_j)}
\]
and if \(A=C_2^2\), then
\[
|\operatorname{Hom}(A,P)|=2^{2r}.
\]
All four Hom groups are nontrivial.  Thus (2) shows immediately that
\(|F_A(P)|>|P|\) whenever \(r\ge2\).

It remains to consider \(P=C_{2^m}\).  For \(A=C_2^2\),
\[
|F_A(C_{2^m})|
 =4\cdot2^{m-1}=2^{m+1}>2^m,
\]
so there is no nonincreasing cyclic source.  For \(A=C_{2^a}\), \(a=1,2,3\),
\[
|F_A(C_{2^m})|=2^{m-1+\min(a,m)}.
\]
For \(a=1\) this is \(2^m\) for every \(m\).  For \(a=2\) or \(3\), it is
\(2^m\) only for \(m=1\) and is strictly larger otherwise.  This proves
every entry in the table.

For \(A=C_2\), multiplication by an odd integer is the identity on the
unique subgroup of order two of \(C_{2^m}\).  Hence
\[
F_{C_2}(C_{2^m})
 \cong C_2\times\operatorname{Aut}(C_{2^m}).
\tag{3}
\]
For \(m=1\) this is \(C_2\).  For \(m=2\), it is \(C_2^2\); for \(m\ge3\),
\[
\operatorname{Aut}(C_{2^m})\cong C_2\times C_{2^{m-2}},
\]
so the right side of (3) has at least two \(C_2\) invariant factors.
By the first paragraph, its automorphism group contains an element of
order three.  Thus, for \(m\ge2\), its \(F_{C_2}\)-successor is not a
\(2\)-group.  In the \(C_4\) and \(C_8\) rows, the only equality source is
\(C_2\); its automorphism group is trivial and
\(\operatorname{Hom}(A,C_2)\cong C_2\), so \(C_2\) is fixed.

Finally suppose \((P_i)\) is a periodic \(F_A\)-orbit consisting only of
abelian \(2\)-groups.  Since \(F_A(P_i)\) is a \(2\)-group,
\(\operatorname{Aut}(P_i)\) is a \(2\)-group, because it embeds as the
complement in the semidirect product.  Choose a member \(P_i\) of maximum
order.  Then \(|F_A(P_i)|\le |P_i|\), so the table applies.  For
\(A=C_2^2\) this is already impossible.  For \(A=C_4\) or \(C_8\) we have
\(P_i\cong C_2\), a fixed point, so the whole orbit is \(C_2\).  For
\(A=C_2\), either \(P_i\cong C_2\), giving the same fixed orbit, or
\(P_i=C_{2^m}\) with \(m\ge2\); in the latter case the next group has
non-\(2\)-automorphism group, contradicting that the orbit consists of
\(2\)-groups.  This proves the claim.

## Computational checks

All GAP scripts are in the present directory and were run with GAP 4.16.1,
`-q -b -o 8g`, and the requested `timeout -s KILL 900` wrapper.  Both read
`../screenlib.g` and start with `ScreenSelfTest`.

* `Ltc_check1.g` / `Ltc_check1.out`.  This enumerates every abelian
  SmallGroup of order \(2^1,\ldots,2^8\) (66 isomorphism types), computes
  its real automorphism group once, and evaluates the exact Hom and
  successor orders for all four twists.  There are 96 inputs with
  \(2\)-group automorphism group.  It reports exactly 10 nonincreasing
  cases: \(C_{2^m}\), \(1\le m\le8\), for \(A=C_2\), and \(C_2\) for
  \(A=C_4,C_8\).  For those ten cases it constructs the real semidirect
  product and checks the fixed-point and odd-successor assertions.
  The transcript ends with:
  `Ltc CHECK1 PASS checked=96 nonincreasing=10`.

* `Ltc_check2.g` / `Ltc_check2.out`.  This independently checks (1) on all
  24 abelian types through order \(256\) having distinct invariant
  exponents, and checks that all 42 other abelian types have odd factors
  in their automorphism groups.  It constructs and checks the actual
  \(C_2\)-fixed points for the twists \(C_2,C_4,C_8\), checks
  \(F_{C_2^2}(C_2)\cong C_2^2\), and for \(m=2,\ldots,8\) checks both
  (3) and that the successor automorphism group has an odd factor.  The
  transcript ends with:
  `Ltc CHECK2 PASS abelian types=66 distinct exponent types=24 fixed C2 twists=3 cyclic exits=7`.

The GAP construction uses the real postcomposition action and
`SemidirectProduct`; neither check uses the misleading `.group` field of
`AutomorphismGroupPGroup`.

## Relevance

This is a sharp seed reduction for the twisted branch of the direct
case.  A nonconstant periodic \(F_A\)-orbit for one of the requested
twists cannot be found by iterating abelian \(2\)-groups: the only
abelian maximum is the already-fixed \(C_2\).  In particular, a
constructive search may discard all abelian SmallGroups seeds, and for
\(C_2\) it may discard every cyclic seed after computing one successor.
The classification is not an existence theorem for nonabelian twisted
orbits and does not settle MO 27861; together with the verified D1
reduction, it removes the entire abelian route while leaving the
nonabelian \(\mathrm L_{\mathrm{twist}}\) leaf open.

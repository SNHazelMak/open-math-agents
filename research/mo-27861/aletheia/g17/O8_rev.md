# O8 (revised): the minimum order in a nonconstant periodic 3-group Aut-orbit is at least $3^9$

## Claim

**Computer-assisted theorem.** Let
\[
G_0,G_1,\ldots,\qquad G_{i+1}\cong\operatorname{Aut}(G_i),
\]
be a nonconstant periodic sequence of finite $3$-groups. Then every
member has order at least $3^9=19683$.

More precisely, if \(P\) is any member of such an orbit and
\(\lvert\operatorname{Aut}P\rvert=3^8\), then
\[
|P:Z(P)|\ge 3^6.
\tag{C1}
\]
This stronger quantifier includes equal-order edges and members that are
not chosen by the extremal tie-break used below. The proof of the
lower-bound theorem uses a source \(P\) of a minimum-order edge; in that
case all remaining possible pairs \((P/Z(P),Z(P))\) are exhausted and
eliminated.

## Proof

All logarithms in this section have base \(3\). For a member \(P\), put
\[
Z=Z(P),\quad I=P/Z,\quad A=\operatorname{Aut}P,\quad W=I/I',\quad
|P/Z|=3^m,\quad |Z|=3^n.
\]
Here and below, a logarithm of the order of an abelian group is its
3-logarithm, and \(d(H)\) denotes its minimum generator number.

We use the following verified consequences of the P3/P2 arguments. They
follow from the centre-fixing Gaschütz theorem, the central-shift
calculation, and the Adney--Yen formula; their statements are included so
that the reduction below can be read without the original drafts.

* On a nonconstant periodic \(p\)-group Aut-orbit, all members have order
  at least \(p^8\), are nonabelian, and have no nontrivial abelian direct
  factor for odd \(p\).
* The exponent \(3^e=\exp Z(G)\) is constant around a \(3\)-group orbit.
  Moreover
  \[
  \exp\!\left(Z(G)\cap\Phi(G)\right)=3^e
  \le\exp(G/G').
  \tag{1}
  \]
* If \(e=1\), every member has order at least \(3^{11}\).
  Thus a putative orbit of minimum order \(3^8\) has \(e\ge2\).
* For a minimum-order source \(P\), chosen as follows, the central
  subgroup used in the local count satisfies a strict inequality:
  - if orders vary, take an edge \(P\to A\) entering the minimum from
    above, so \(|A|=3^8<|P|\);
  - if orders are constant, take a member with largest centre, so
    \(|A|=|P|=3^8\).
  In either case the local extremal hypothesis gives class at least
  three and
  \[
  h<n+u,
  \tag{2}
  \]
  where
  \[
  u=\log|Z(I)|,\qquad h=\log|\operatorname{Hom}(W,Z)|.
  \]
* Without the extremal tie-break, \((2)\) may be replaced only by
  \(h\le n+u\).

The centre-fixing theorem gives \(o:=\log|A:I|\ge1\); if \(o=1\), every
automorphism of \(P\) fixes \(Z\) pointwise. Hence, on the minimum-order
source in a putative counterexample,
\[
|A|=3^8,\qquad m=8-o\le7.
\tag{3}
\]

### 1. The finite local census

Let \(T\) be the kernel of
\(\operatorname{Aut}P\to\operatorname{Aut}I\), let
\[
X=\{\alpha\in T:\alpha|_Z=1\}\cong\operatorname{Hom}(W,Z),
\]
and put \(t=\log|T|\). Conjugation gives
\(T\cap I=Z(I)\), and every element of \(T\) centralises \(I\).
The group \(X\) is abelian and
\[
Z(I)\cong Z_2(P)/Z\hookrightarrow\operatorname{Hom}(W,Z).
\tag{4}
\]

Let \(U=P/P'\), let \(U'\) be the group obtained from \(U\) by replacing
its largest cyclic factor by one of order \(\exp Z\) if necessary, and
put \(t_0=\log|\operatorname{Hom}(U',Z)|\). The central-shift count gives
\[
t\ge t_0,\qquad
|I\cdot T|=3^{m+t-u}\le3^8,\qquad
v+t_0\le8,
\tag{5}
\]
where \(v=m-u\). It also gives \(v\ge2\).  Since the invariants of
\(Z(I)\) embed in those of \(\operatorname{Hom}(W,Z)\), the following
filters are necessary:

* **(F0)** \(3\le m\le7\), \(n\ge8-m\), \(\exp Z\ge9\), and \(n\le6\);
* **(F1)** \(v+t_0\le8\);
* **(F2)** the elementary divisors of \(Z(I)\) embed termwise in those of
  \(\operatorname{Hom}(W,Z)\);
* **(F3)** \(h<n+u\) for the extremally chosen source, or
  \(h\le n+u\) for an arbitrary incoming edge.
* **(F4)** if \(m=7\), then \(o=1\), \(T=X\), and
  \(\exp W\ge\exp Z\);
* **(F8)** if \(m=7\), then \(h\in\{u,u+1\}\). When \(h=u\),
  \(Z(I)\cong X\); when \(h=u+1\),
  \(\exp(Z(I)\cap\Phi(I))\ge\exp Z\).

The last assertion follows as follows. Since \(A=I X\) and \(I,X\)
centralise one another,
\[
\Phi(A)=\Phi(I)X^3.
\]
Also \(Z(A)\le X\), while (1), applied to the successor \(A\), gives
\(\exp(Z(A)\cap\Phi(A))=3^e\). If
\(a\in Z(A)\cap\Phi(A)\), write \(a=ix^3\) with
\(i\in\Phi(I)\), \(x\in X\). Since \(a,x^3\in X\), \(i\in X\cap I\),
so \(i\in Z(I)\cap\Phi(I)\). Therefore the exponent of
\(Z(I)\cap\Phi(I)\) is at least \(3^e\).

For the exhaustive stage, take a Schur cover
\[
1\to K\to C\to I\to1,\qquad K\cong M(I),
\]
and a set of commuting-pair commutators in \(K\) obtained from lifts of
elements of \(I\). For a map \(\chi:K\to Z\), call \(\chi\) **good** if
the induced pairing
\[
b\longmapsto
\bigl(g\longmapsto\chi([\widetilde b,\widetilde g])\bigr)
\]
is injective on \(\Omega_1Z(I)\). Let \(R\) be the number of good maps.
Hopf's formula and the central-extension marking count give the three
further necessary tests
\[
\begin{aligned}
&\text{(F5)} &&\exp M(I)\ge \exp Z(I),\\
&\text{(F6)} &&|\operatorname{Aut}I|\,|\operatorname{Aut}Z|
   <3^8|\operatorname{Hom}(M(I),Z)|,\\
&\text{(F7)} &&|\operatorname{Aut}I|\,|\operatorname{Aut}Z|
   \le3^8R.
\end{aligned}
\tag{6}
\]
The zero map is not good, which explains the strict inequality in
(F6). In (F7), failure means that the orbit under the marking
action is too large to fit into the available full-centre marked
extensions.

The exact census used all 23 abelian \(3\)-groups \(Z\) of orders
compatible with (F0), all 9860 nonabelian groups \(I\) of orders
\(3^3,\ldots,3^7\), and every pair passing the cheap filters. The
results are:

| \(m\) | strict-(F3) pairs | killed by F5 | F6 | F7 | survive | additional equality-(F3) pairs (survivors) |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 1 | 1 | 0 | 0 | 0 (0) |
| 4 | 15 | 3 | 7 | 5 | 0 | 3 (0) |
| 5 | 91 | 37 | 50 | 2 | 2 | 10 (1) |
| 6 | 514 | 147 | 331 | 33 | 3 | 37 (0) |
| 7 | 488 | 407 | 80 | 1 | 0 | 0 (0) |

Thus all 1160 distinct pairs in the cheap census have a decision. The
strict survivors are exactly
\[
\begin{array}{c|c|c}
I&Z&R\\ \hline
\operatorname{SmallGroup}(243,26)&C_{27}&24\\
\operatorname{SmallGroup}(243,28)&C_{27}&6\\
\operatorname{SmallGroup}(729,87)&C_9&12\\
\operatorname{SmallGroup}(729,300)&C_9&432\\
\operatorname{SmallGroup}(729,370)&C_9&18
\end{array}
\tag{7}
\]
and the sole extra survivor when equality is allowed in (F3) is
\[
I=\operatorname{SmallGroup}(243,2),\qquad Z\cong C_9\times C_3,\qquad R=576.
\tag{8}
\]

### 2. Lemma E and the equality survivors

If equality holds in (F7), the marking orbit of \(P\) has size
\[
\frac{|\operatorname{Aut}I|\,|\operatorname{Aut}Z|\,|X|}
     {|A|}
 =R|X|.
\]
There are at most \(R|X|\) marked full-centre extensions having a good
restriction to \(K\). Hence equality forces the orbit to contain every
such extension. In particular, for every good \(\chi\), the pushout
\[
E_\chi=(C\times Z)/
\{(k,\chi(k)^{-1}):k\in K\}
\]
has centre exactly \(Z\) and is isomorphic to \(P\).
Consequently \(|\operatorname{Aut}E_\chi|=3^8\).

This applies to the equality rows in (7):

* For \((243,26),C_{27}\),
  \(|\operatorname{Aut}I|\,|\operatorname{Aut}Z|=157464=3^8\cdot24\).
  The 24 pushouts have automorphism orders
  \[
  78732\ (18\text{ times}),\quad 354294\ (4),\quad708588\ (2),
  \]
  never \(3^8=6561\).
* For \((729,87),C_9\),
  \(|\operatorname{Aut}I|\,|\operatorname{Aut}Z|=78732=3^8\cdot12\).
  The 12 pushouts have automorphism orders
  \[
  177147=3^{11}\ (6),\quad531441=3^{12}\ (4),\quad1062882\ (2),
  \]
  again never \(6561\).
* For \((729,300),C_9\), equality holds with \(R=432\). It is
  eliminated by the Frattini argument below.

Lemma E does **not** apply to a strict inequality. In particular it is
not applicable to
\((243,28),C_{27}\) or \((729,370),C_9\).

### 3. The strict survivors and the new Frattini elimination

For \((243,28)\) with \(Z=C_{27}\), the data are
\(m=5\), \(P\) has order \(3^8\), and \(Z(P)\) is cyclic. The
Ban--Zhang--Yu lower bound for odd primes with cyclic centre and central
quotient \(p^5\) says that either \(2|P|\) or \(3|P|\) divides
\(|\operatorname{Aut}P|\). This contradicts \(|\operatorname{Aut}P|=|P|\).

For both \(I=\operatorname{SmallGroup}(729,300)\) and
\(I=\operatorname{SmallGroup}(729,370)\), with \(Z=C_9\), the GAP census
gives
\[
W\cong C_3^3,\qquad Z(I)\cong C_3^2,\qquad X\cong C_3^3.
\]
Thus \(v=4\), \(h=3\), and \(t_0=4\). From (5),
\[
4=t_0\le t\le8-v=4,
\]
so \(t=4\), \(A=IT\), and \([T:X]=3\).

Every member of \(T\) centralises \(I\); conversely
\(C_A(I)=T\). Hence \(Z(A)\le T\). Since \(I\) and \(T\)
centralise one another,
\[
\Phi(A)=\Phi(I)\Phi(T).
\tag{9}
\]
Because \(X\) has index \(3\) in \(T\),
\(\Phi(T)\le X\); also \(I\cap T=Z(I)\le X\), since every inner
automorphism fixes \(Z\). If \(a\in T\cap\Phi(A)\), write \(a=it\)
according to (9). Then \(i=at^{-1}\in I\cap T\le X\), and therefore
\[
Z(A)\cap\Phi(A)
 \le T\cap\Phi(A)
 \le (T\cap\Phi(I))\Phi(T)
 \le X.
\tag{10}
\]
Since \(X\) is elementary abelian of exponent \(3\), (10) says
\(\exp(Z(A)\cap\Phi(A))\le3\). This contradicts (1), which gives exponent
\(9\) because \(A\) is on the same orbit and \(\exp Z=9\).
This argument uses no assumption that \(T\) is abelian.

It eliminates both remaining \(m=6\) survivors, including the strict
inequality row \(I=729,370\).

### 4. Repair of the quantifier in the small-central-quotient statement

For an arbitrary orbit member with \(|A|=3^8\), the extremal hypothesis
need not justify strict (F3), so we use \(h\le n+u\). The census then
adds precisely the pair (8) to the small-\(m\) possibilities. Its GAP
invariants are
\[
m=5,\quad W\cong C_9^2,\quad
Z(I)\cong C_3^3,\quad X\cong C_9^2\times C_3^2.
\]
Here \(h=6\) and \(u=3\), so
\[
|IX|=3^{m+h-u}=3^8=|A|.
\]
Thus \(A=IX\). Since \(I\) and \(X\) commute and \(X\) is abelian,
\(X\le Z(A)\), and conversely \(Z(A)\le C_A(I)=X\); hence \(Z(A)=X\).
Furthermore
\[
\Phi(A)=\Phi(I)X^3,\qquad
Z(A)\cap\Phi(A)
 =(Z(I)\cap\Phi(I))X^3.
\tag{11}
\]
The right side has exponent at most \(3\): \(Z(I)\) is elementary
abelian and \(X\) has exponent \(9\). This again contradicts (1), since
\(\exp Z=9\). Therefore (C1) holds for every orbit member, not merely
the chosen extremal source.

All five strict survivors in (7) and the extra equality case (8) have now
been eliminated. Hence no nonconstant periodic \(3\)-group orbit has a
member of order \(3^8\). Since the verified general lower bound is
\(3^8\), every member has order at least \(3^9\). This proves the
claim. \(\square\)

## Computational checks

The files and checks are in this directory and use GAP 4.16.1,
SmallGroups and AutPGrp. Automorphism successors were converted by
`IsomorphismPcGroup` (or, for a nonsolvable result, `IsomorphismPermGroup`);
no `.group` member of an automorphism-group object was used.

The fresh reruns for this revision were:

* `O8_ver1.g` with `O8_FULL=1` → `O8_rev_check.out`.
  It completed without `DEFER`, error, or unfinished row. Its range
  summaries are
  - \(27\): strict pairs 2, all rejected;
  - \(81\): 15 strict pairs, all rejected, 3 nonstrict extras;
  - \(243\): 91 strict pairs with 2 survivors, and 10 extras with 1 survivor;
  - \(729\): 514 strict pairs, 3 survivors, and 37 extras with 0 survivors;
  - \(2187\): 488 strict pairs, no survivor.
* `O8_ver1_mobius.g` → `O8_rev_mobius.out`.
  Independent Schur-extension coordinates fed into the Smith-form and
  subspace-lattice count reproduced
  \[
  R=576,24,6,12,432,18,0
  \]
  for the extra \(243,2\) case, the five strict survivors, and the
  \(m=7\) equality case \((2187,4378),C_9\).
* `O8_s1_screen.g` → `O8_rev_screen.out`.
  The trusted self-tests passed. Direct construction of all good
  pushouts reproduced the centre, multiplicities, good-map counts, and
  automorphism-order spectra for \((729,87)\), \((243,28)\), and
  \((243,26)\), and printed `SCREEN PASS`.

The exact count \(R\) was cross-checked in two ways. In `O8_core.g`,
Möbius inversion over the subspace lattice of
\(\Omega_1Z(I)\cong\mathbb F_3^k\) uses the coefficient
\[
\mu(0,E)=(-1)^j3^{\binom j2}\qquad (j=\dim E).
\]
The independent run also enumerated all homomorphisms from the torsion
part of the relation-module kernel in a Schur extension and tested all
order-three central rows directly. The two methods agreed on every
reported \(R\).

## Relevance

By the previously verified S1 and P3 results, every member below order
18432 in a nonconstant periodic finite Aut-orbit is either a \(2\)-group
or a \(3\)-group of order \(3^8\). The present theorem eliminates the
entire \(3^8\) frontier. Consequently:

* every member of a nonconstant periodic orbit of finite \(3\)-groups
  has order at least \(3^9=19683\);
* below 18432 every member of an arbitrary finite nonconstant periodic
  Aut-orbit must now be a \(2\)-group.

This is a lower bound, not a resolution of MathOverflow 27861: it does
not construct a nonconstant periodic orbit and does not exclude every
larger \(2\)-group or \(3\)-group.

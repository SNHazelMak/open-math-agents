# Review: `leaf_O4_strictEven_partialLarge_draft.md`

**Verdict: ACCEPT as a split.** The draft correctly does not claim to close the
whole `leaf_O4_strictEven_partialLarge`.  Its six closed rows in §6, including
the main elementary-\(I\) theorem, are proved.  The two residual rows in §6 are
properly left open.  No citation from a do-not-cite list is used.

## 1. Mechanical screen

I ran

```text
lean/L4b/leaf_O4_strictEven_partialLarge_check.g
```

with GAP 4.16.1 and the requested shared-library settings.  Every assertion
passed:

| Screen | Output |
|---|---|
| product/derived-square/intersection/kernel/deep/shallow tests | `[398,398,377,377,42,14]` |
| centralizer-cut control | `[2048,1024,256,8,512,4,2]` |
| action-layer tests | `[68,33,33,33]` |
| line/Frattini/omega tests | `[3564,88,30516,88,176]` |

The numbers agree with §7.  In particular, the action control checks the
claimed equality of the binary characters, the fixed-index hypothesis, the
order-four coset, \(B^4=\langle y\rangle\), and the nonzero fourth powers.
The other scripts test the line formula and the centralizer/double-Frattini
comparison.  They are correctly described as local controls, not as checks of
the simultaneous witness hypotheses.

There is no Lean replacement file in the draft.  Thus the appropriate
mechanical check is the supplied GAP screen rather than a `check.py` run.

## 2. Hypotheses and citation audit

The leaf is the skeleton row

\[
  2a<e,\qquad k\ge 2 .
\]

Since all intersection indices are powers of two, \(k\le a\) and \(k\ge2\)
imply \(a\ge2\).  The elementary-centre statements in the L3 setup therefore
apply.  The draft retains exactly the required plane, minimum-witness,
\(s=1\), \(b=1\), and strict even hypotheses.

The external facts used are:

* the reviewed L2 O4 setup and strict-weight consequences;
* L3 `leaf_O4_strictEven_draft.md` §§1–3 and 8, as accepted by its review;
* F4, exterior involutions, which is closed in `CASETREE.md`;
* F13, the descent lemma, which is both closed in `CONTEXT.md` and proved in
  `Skeleton.lean`;
* the standard CD lattice/optimal-pair facts already part of the O4 setup.

All are proved in `CONTEXT.md`/`CASETREE.md`.  The draft explicitly does not use
L3 §9, the unverified r13 items, C8, CJ1, H8.4, or lift-independence of raw
lift squares.  It also does not use \(C_P(M)=Z(M)\).  No do-not-cite item is
used.

## 3. Index-two action

The §2 calculation is correct.  On the abelian bottom \(B\), the two
binary functions in

\[
 (g^2-1)b=(2\beta_g+\beta_g^2)b
          =(\rho(b)+\mu_g(b))y_g
\]

have the ranges asserted in the draft.  If \(y_g\ne0\), the fixed-index bound
forces \(g^2\in H\), hence \(\mu_g=\rho\).  If \(y_g=0\), multiplication by
an operator with \(y_g\ne0\) forces \(\mu_g=0\); so the statement does not
silently assume a single operator.

The only alternative \(\rho=0\) is indeed forbidden by the accepted L3 §3
proper-plane lemma.  For \(\rho\ne0\), choosing \(b\) with \(\rho(b)=1\)
gives \(2p=y_g\), and therefore

\[
 4B=S^2=[S,M]=\langle y\rangle,\qquad \Omega(S)=U.
\]

In particular \(B^4\) is a nontrivial order-two subgroup.  Its normality
makes \(y\in R\).

I also checked the two supporting centralizer details:

* If \(T\not\le\ker\rho\), correcting a lift by an element of \(T\) makes
  \(\ker\rho+D=M\), contradicting L3 §3.  Thus one exterior direction is
  in \(\ker\rho\) and the other two are outside it.
* If \(p\notin I\), then \(C_B(L)=I\) supplies an \(\ell\in L\) moving \(p\);
  hence a \(\rho=1\) commutator shows \(S\le T_0\).  The same inclusion is
  immediate if \(p\in I\).

The latter inclusion implies that \([B,C]\) is elementary: a commutator
\([b,c]\) satisfies
\([b,c]^2=[b^2,c]=1\), since \(b^2\in S\le T_0\) and \(C\) centralizes
\(T_0\).

## 4. Frattini comparison

The sharp comparison in §2 is valid and was re-derived.  From the accepted
L3 index-two comparison,

\[
 |A\cap S_*|\ge 2|A\cap S|.
\]

But \(A\le H\) gives \(A\cap W=A\cap R\), \([S_*:W]=2\), and \(S\) contains
\(U\).  Thus \(A\cap S_*\) has order at most \(2|A\cap R|\), while
\(A\cap S\) has order at least \(|A\cap R|\).  Equality is forced at both
ends:

\[
 A\cap S=A\cap R,\qquad [A\cap S_*:A\cap R]=2.
\]

Consequently the representative of \(S_*-W\) occurs in \(A\), and

\[
 \Phi(N)\cap D\le AW,\qquad
 N'\le AW,\qquad \Phi(N')\le K.
\]

The statement \(K(M)=K\langle y\rangle\) is also correct: \(A\) centralizes
\(B\), hence \(A\) centralizes \(S\), and the only square contribution of
\(S\) is \(S^2=\langle y\rangle\).

## 5. The first two tests

**First test: if \(p\notin I\), then \(y\in K\).**  On the zero character line,
\([b_0,J]\le\Omega(I)\).  Therefore
\([G_{v_0},J]\le[N,J]\Omega(I)\), and the latter is a central product of
\([N,J]\) with an elementary subgroup.  Its Frattini subgroup is unchanged.
The rule \(\Phi([G_v,J])\), with \(J=H_{G_v}\), is intrinsic and has constant
order.  Equality on \(v_0\) therefore transfers to all lines.  On a
\(\rho=1\) line, \([b,\ell]^2=y\), giving

\[
 y\in\Phi([N,J])\le\Phi(N')\le K .
\]

No equality of raw lift squares is assumed.

**With `clean`: \(b_0^2\in U-R\).**  The calculations

\[
 r_b=d_b^2=[b^2,t]\in R,\qquad [T,D]\le R,\qquad
 [d_b,\Phi(N)]=1
\]

are justified by the sharp intersection comparison and the `clean`
hypothesis.  In detail, an element of \([d_b,t]\) is an involution in
\(B\cap AW\); its \(A\cap B\) factor belongs to \(O_M\le U\), and then
\(A\cap U\le R\).  Thus \([d_b,t]\in R\).

The line formula

\[
 \Phi(G_{bD})=\Phi(N)E_b\langle d_b\rangle,\qquad
 K(G_{bD})=K(N)E_b^2\langle r_b\rangle
\]

is correct.  The right side of the first equality is a subgroup because
\(E_b\) and \(d_b\) lie in the abelian bottom \(B\), centralize the relevant
Frattini factors, and the quotient by it is elementary abelian.  On the
zero line \(E_{b_0}\le U\).  If \(b_0^2\in R\), the order comparison
transfers \(K(G_{v_0})=K(N)\) to every line, and the common nontrivial
subgroup \(K(M)=K(N)\) gives F13 descent.  Hence
\(b_0^2\in U-R\), as claimed.

This proves `movingSquare`.  It also shows how the assertion is intrinsic:
the witness is not transported through a chosen lift.

## 6. The main cut when \(y\in K\)

Section 4 contains the main new argument, and I checked its two potentially
delicate transitions.

1. Equality \(K(M)=K(N)=K\) follows from \(K(M)=K\langle y\rangle\),
   inclusion \(K=K(D)\le K(N)\), and equality of the kernel orders.
   For every line,

   \[
   K(G_v)=K\langle r_b\rangle.
   \]

   If \(r_b\in K\) on one line, equality of the three intrinsic orders makes
   \(K(G_v)=K\) on every line and F13 applies.  Therefore each \(r_b\) is
   nonzero modulo \(K\).  With \(b_2=b_0b_1\), the three classes
   \(r_{b_0}=z\), \(r_{b_1}\), and \(r_{b_2}=zr_{b_1}\) are distinct
   nonzero classes.

2. In the displayed form \(x=ns\) of an element of
   \(Q_v=\Omega(C\cap\Phi(G_v))\), an odd \(d_b\)-power is impossible because
   \(n^2,s^2\in K\) while \(r_b\notin K\).  Thus only the \(\Phi(N)E_b\) part
   occurs.  This establishes both (6) and (7).

If \(O_N\not\le R\), an element of \(O_N\cap(W-R)\) is moved by every
exterior lift.  Hence \(Y_v=C_{G_v}(Q_v)\le N\) on every line.  At \(v_0\),
\(D\le Y_{v_0}\), so \(K(Y_{v_0})=K\); intrinsic order equality then gives
descent.

For the remaining case \(O_N\le R\), the line \(v_0\) has
\(Q_{v_0}\le U\), contains \(b_0^2\in U-R\), and therefore has
\([Q_{v_0},G_{v_0}]=\langle z\rangle\) and
\(Y_{v_0}=G_{v_0}\cap MC\).  Both are intrinsic properties, and thus transfer
to the other two lines.  The assertion that every involution of \(G_v\)
lies in \(Y_v\) follows from the defining equal-index product and F4; no
marking \(MC\) is transported as a subgroup.

The claim \(D\) centralizes \(Q_{v_1}\) and \(Q_{v_2}\) is also sound:

* \(Q_{v_i}\cap(U-R)\) is empty, since its commutator would put \(z\) in
  \(K(G_{v_i})=K\langle r_{b_i}\rangle\), which contradicts the three
  distinct classes.
* If \(x=ns\), then \(s b_i^{-2}\in U\), is in \(C\cap\Phi(G_{v_i})\), and
  is involutory.  Hence it is in \(Q_{v_i}\); by the previous sentence it is
  in \(R\).  Thus every element outside \(R\) of \(Q_{v_i}\) lies in
  \(\Phi(N)b_i^2R\).
* For representatives \(x_i\), the element \(x_1x_2\) lies in
  \(\Phi(N)b_0^2R\), belongs to the abelian group \(C\), and is involutory.
  Since \(b_0^2\in U-R\), squaring its expression yields
  \(x_1x_2\in O_Nb_0^2R\subseteq U-R\).  It is therefore centralized by
  \(D\) and moved to \(z\) by the odd lift.
* If \(D\) had a common nontrivial action on the two \(Q_{v_i}\), the two
  order-two commutator groups would coincide inside
  \(K(G_{v_1})\cap K(G_{v_2})=K\).  The distinct contributions of the
  \(\langle r_{b_i}\rangle\) factors and
  \([x_1x_2,t]=z\) then put \(z\in K\), a contradiction.

Finally, \(Y_v=G_v\cap MC\): it contains \(D\), \(t^2\), and an exterior
even involution, which generate that index-two subgroup.  Expanding its
Frattini subgroup gives

\[
 A\le\Phi(Y_v)\le AWS[B,C].
\]

Here \(T\) centralizes \(AW\), \(S^2=\langle y\rangle\le K\), and
\([B,C]\) is elementary.  Hence \(K(Y_v)=K\) on all lines, and F13 applies.
This closes the deep branch under `clean`.

## 7. The residual tests

### 7.1. Deep, not clean

In §5a, the condition for
\[
 \Delta:T_0\longrightarrow (R/(R\cap K))^2,\qquad
 h\mapsto(h^2,[h,t^2])
\]

to be a homomorphism is checked: \(T_0\) is abelian, the square image and
the commutator image lie in central \(R\), and \(C\) centralizes \(T_0\).
The kernel is exactly
\[
 \{h\in T_0:h^2\in K,\ [h,\Phi(N)]\le K\}.
\]

For every \(b\notin T\), either \(d_b\notin T_0\) or
\(d_b\in T_0-\ker\Delta\) would make the intrinsic line rule
\(\Phi(\Phi(G_v)\cap J)\) equal \(K\), with equality transferred to all
lines.  Thus (8) is necessary.  Since \(b\mapsto d_b\) is additive,
\(B-T\) generates \(B\), (8) gives \([B,P]\le T_0\).  The kernel of
\(\Delta\circ d\) lies in \(T\), and \(|B/T|=4\), so
\([T_0:\ker\Delta]\ge4\).  Hence the `largeMap` predicate in §6 is exactly
the proved necessary test, and failure closes the row.

### 7.2. Shallow

In §5b, the derived-subgroup formula
\[
 G_{bD}'=N'[b,D]\langle d_b\rangle
\]

gives
\[
 \Phi(G_{bD}')=L_N\langle y^{\rho(b)},r_b\rangle.
\]

Equality of the line orders forces:

\[
 z\notin K,\qquad zy\in L_N,\qquad
 \Phi(G_v')=L_N\langle y\rangle
\]

for all \(v\).  The exclusion \(z\in K\) and the implication
\(zy\notin L_N\) are therefore valid.  The extra
\(d_{b_0}\in T_0\) follows by the same order comparison applied to
\(\Phi(G_{v_0}'\cap J)\); otherwise that line has value \(L_N\) while the
two other lines contain \(L_N\langle y\rangle\), contradicting intrinsic
line order equality.

Together with §§2–3 this proves all six predicates used in the shallow
closed row.

## 8. Outcome for the skeleton

The following claimed sub-branches are fully closed:

1. \(s_B=1\), by the accepted L3 §3 proper-plane obstruction.
2. \(s_B=2\), `deep`, and `clean`.
3. \(s_B=2\), `deep`, and not `largeMap`.
4. \(s_B=2\), not `deep`, and not `inner`.
5. \(s_B=2\), not `deep`, and not `movingSquare`.
6. \(s_B=2\), not `deep`, and \(z\in K\) or
   \(zy\notin\Phi(N')\).
7. \(s_B=2\) with elementary \(I\) and \(k\le4\), independently by L3 §8.

Rows 4–6 may be merged exactly as in the draft's single shallow closed row.

The correctly identified residual branches are:

* \(s_B=2\), not `deep`, `inner`, `movingSquare`, \(z\notin K\),
  \(zy\in\Phi(N')\), with \(I\) non-elementary;
* \(s_B=2\), `deep`, not `clean`, `largeMap`, and (\(I\) non-elementary or
  \(k\ge8\));
* \(s_B\ge4\).

These exhaust the possible power-of-two index \([S_B:U]\).  The claimed
uniform elementary-\(I\) closure is therefore correct for every \(k\): in
that case the theorem gives \(y\notin K\), hence \(p\in I\), but \(p\) has
order four.  The \(B^2\not\le I\) partial closure is also valid without an
exponent restriction.


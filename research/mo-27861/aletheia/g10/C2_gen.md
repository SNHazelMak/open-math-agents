# Two order-preserving arrows can collapse immediately to a fixed point

## Claim

For every finite group \(H\), put \(A(H)=\operatorname{Aut}(H)\), and let
\(G_1=A(G_0)\) and \(G_2=A(G_1)\). Then
\[
 |G_i|=|G_{i-1}|\quad (i=1,2)
 \Longleftrightarrow
 |\operatorname{Out}(G_{i-1})|=|Z(G_{i-1})|\quad (i=1,2).
\]
This criterion does not imply a return: for the GAP-constructed group
\[
X=2^{1+4}_{-}\!:\!B,\qquad B\leq\operatorname{Aut}(2^{1+4}_{-}),\quad
|B|=20,\quad B\cap\operatorname{Inn}(2^{1+4}_{-})=1,\quad B/B'\cong C_4,
\]
defined exactly by `C2_check_candidate.g`, one has \(X\cong
\operatorname{SmallGroup}(640,21455)\), \(A(X)\cong
\operatorname{SmallGroup}(640,21536)\), \(X\not\cong A(X)\), and
\(A^2(X)\cong A(X)\). In particular
\[
 |\operatorname{Out}(X)|=|Z(X)|=2,\qquad
 |\operatorname{Out}(A(X))|=|Z(A(X))|=2,
\]
while the second arrow is onto a fixed point, not a return to \(X\).

## Proof

For any finite group \(H\), conjugation is the homomorphism
\[
\iota_H:H\longrightarrow\operatorname{Aut}(H),\qquad
\iota_H(h)(x)=hxh^{-1}.
\]
Its kernel is
\[
\{h\in H:hxh^{-1}=x\text{ for all }x\in H\}=Z(H),
\]
and its image is \(\operatorname{Inn}(H)\) by definition. The first
isomorphism theorem therefore gives
\[
|\operatorname{Inn}(H)|=\frac{|H|}{|Z(H)|}.
\]
The outer automorphism group is the quotient
\(\operatorname{Out}(H)=\operatorname{Aut}(H)/\operatorname{Inn}(H)\).
Thus
\[
\frac{|A(H)|}{|H|}
 =\frac{|\operatorname{Out}(H)|\,|\operatorname{Inn}(H)|}{|H|}
 =\frac{|\operatorname{Out}(H)|}{|Z(H)|}.
\]
Consequently, \(|A(H)|=|H|\) if and only if
\(|\operatorname{Out}(H)|=|Z(H)|\). Applying this with
\(H=G_0\) and then \(H=G_1\) proves the displayed equivalence, including
the fact that it is an equality of orders rather than an isomorphism
assertion. This is the standard conjugation/exact-sequence argument
(`Inn(H) ≅ H/Z(H)`) underlying the outer automorphism group; see, for
example, Robinson, *A Course in the Theory of Groups*, 2nd ed., §1.5.

The GAP construction was run by an exact finite-group computation:
`ExtraspecialGroup(32,"-")` constructs \(2^{1+4}_{-}\); the code maps
its automorphism group to a permutation group, enumerates the relevant
conjugacy classes of subgroups \(B\), and forms the semidirect product.
GAP identifies the resulting groups as the two distinct SmallGroups
entries \((640,21455)\) and \((640,21536)\). Its exact
`AutomorphismGroup` and `IsomorphismGroups` computations give
\[
X\not\cong A(X),\qquad A^2(X)\cong A(X),\qquad
|Z(X)|=|Z(A(X))|=2,
\]
and orders \(640\) at all three levels. Substitution in the proved order
formula yields \(|\operatorname{Out}(X)|=2\) and
\(|\operatorname{Out}(A(X))|=2\). Hence both arrows preserve order,
although the alleged period-two return \(A^2(X)\cong X\) fails. The
isomorphism tests, not just the displayed order equality, establish the
last claim.

## Computational checks

### `C2_check1.g`

Actually run with GAP 4.16.1 and a 900-second `timeout`; output:

```text
G_order=640
G_id=[ 640, 21455 ]
A_order=640
A_id=[ 640, 21536 ]
B_order=640
G_is_A=false
A_is_B=true
G_centre=2 [ 2 ]
G_ab=[ 4 ]
G_out=2
A_centre=2 [ 2 ]
A_ab=[ 2, 4 ]
A_out=2
```

Here `G` is \(X\), `A` is \(\operatorname{Aut}(X)\) converted to a
permutation group, and `B` is its automorphism group. The printed
outer-automorphism orders are computed by the proved ratio formula.

### `C2_check2.g`

This check applies the same ratio and isomorphism tests to several
smaller known one-step collapses:

```text
[ 12, 1 ] order=12 -> 12 -> 12 |Out|/|Z|=2/2 and 2/
2 firstIso=false secondIso=true return=false
[ 12, 5 ] order=12 -> 12 -> 12 |Out|/|Z|=12/12 and 2/
2 firstIso=false secondIso=true return=false
[ 48, 28 ] order=48 -> 48 -> 48 |Out|/|Z|=2/2 and 2/
2 firstIso=false secondIso=true return=false
[ 240, 90 ] order=240 -> 240 -> 240 |Out|/|Z|=2/2 and 2/
2 firstIso=false secondIso=true return=false
```

The line break before the final `2` in each line is GAP terminal
wrapping. In every case both order ratios are one, but the exact return
test is false.

### `C2_check_candidate.g` under `eval.py`

Actually evaluated at depth 8, cap 1,000,000 and timeout 600 seconds:

```json
{"cand": "C2_check_candidate.g", "status": "ok", "D": null, "pair": null, "end": ["period", "1", "2"], "tower": [[640, 2, "640,21455"], [640, 2, "640,21536"], [640, 2, "640,21536"]], "SOLVE": false}
```

Thus the independent evaluator also detects the eventual period-one
fixed point at level one.

## Relevance

The ordinary search signal \(|\operatorname{Aut}(H)|=|H|\) is exactly
the equation \(|\operatorname{Out}(H)|=|Z(H)|\), and checking that
equation at two consecutive levels still does not test periodicity.
The explicit \(640\)-order example shows the strongest false positive
short of a return: all three orders and both centre orders agree, while
\(\operatorname{Aut}(X)\) has already become a fixed point. Therefore a
constructive search for a 2-cycle must apply the sharper predicates
\[
\operatorname{Aut}(\operatorname{Aut}(X))\not\cong\operatorname{Aut}(X)
\quad\text{and}\quad
\operatorname{Aut}^2(X)\cong X.
\]
The first rules out precisely the fixed-point collapse exhibited here;
the second is the remaining isomorphism problem rather than an order
problem.

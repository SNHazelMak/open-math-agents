# C3 — Two-generated groups of orders \(3^6\) and \(3^7\) with \(3\)-group automorphism group

## Claim

Let
\[
\mathcal F=\{P:\ |P|\in\{3^6,3^7\},\ d(P)=2,\ 
\operatorname{cl}(P)\ge3,\ |Z(P)|\ge9,\ 
\operatorname{Aut}(P)\text{ is a }3\text{-group}\},
\]
where \(d(P)=d(P/\Phi(P))\) is the minimum number of generators.  The GAP
SmallGroups census over these two orders contains exactly \(49\) isomorphism
types in \(\mathcal F\), and for every one of them
\[
|\operatorname{Aut}(P)|>|P|.
\]
Consequently, no finite periodic automorphism orbit is wholly contained in
\(\mathcal F\): its orders would strictly increase at every step, which is
impossible on a closed finite cycle.

## Proof

For the two orders in question, `SmallGroup(n,i)` with
\(1\le i\le\mathtt{NrSmallGroups}(n)\) is the exhaustive, non-redundant
SmallGroups catalogue.  GAP reports `NrSmallGroups(729)=504` and
`NrSmallGroups(2187)=9310`.  The scripts below use the following exact
conditions:

1. `Length(AbelianInvariants(G))=2`.  Since the Burnside basis theorem
   identifies \(G/\Phi(G)\) with \(G/G'G^p\), and GAP's
   `AbelianInvariants(G)` is a cyclic decomposition of \(G/G'\), this is
   precisely the assertion \(d(G)=2\) for the groups retained by the other
   filters.  (In this catalogue run it is also checked directly by the
   decomposition of the abelianization.)
2. `NilpotencyClassOfGroup(G)>=3`;
3. `Size(Centre(G))>=9`;
4. `IsPGroup(AutomorphismGroup(G))` and
   `PrimePGroup(AutomorphismGroup(G))=3`.

`AutomorphismGroup` constructs the exact automorphism group represented as a
permutation group.  Thus its order and primality are exact catalogue
computations, not heuristics.

The completed runs gave:

| \(|P|\) | all groups tested | passing (1)–(3) | also passing (4) |
|---:|---:|---:|---:|
| \(3^6=729\) | 504 | 56 | 6 |
| \(3^7=2187\) | 9,310 | 262 | 43 |

The automorphism-order profiles of the \(49\) groups passing (4) were

\[
\begin{array}{c|rrrrr}
|P|&3^7&3^8&3^9&3^{10}&3^{11}\\ \hline
729&2&3&1&0&0\\
2187&0&5&5&28&5
\end{array}
\]
where the header omits \(3^{12}\) and larger powers because none occurred.
In particular the minimum ratio in both rows is three.

No isomorphism test can be obscured by a convention for identifying groups:
on every member of the retained family, the two group orders are unequal.
An isomorphism preserves order, so \(\operatorname{Aut}(P)\not\cong P\).

Finally, suppose \(P_0,P_1,\ldots,P_{m-1}\) were a periodic orbit with every
\(P_i\in\mathcal F\) and \(P_{i+1}\cong\operatorname{Aut}(P_i)\), with
indices modulo \(m\).  The displayed order profiles would give
\[
|P_{i+1}|> |P_i|
\]
for every \(i\), hence
\[
|P_0|<|P_1|<\cdots<|P_{m-1}|<|P_0|,
\]
a contradiction.  This proves the claim.

## Computational checks

All computations used GAP 4.16.1, `-q -b -o 8g`, inside the supplied
`timeout -s KILL` wrapper.  The log files were produced by the commands
actually run and are adjacent to the scripts.

* `C3_check1.g`–`C3_check4.g` are the four 126-ID/127-ID chunks covering all
  504 groups of order 729 under the broader necessary filters
  \(\operatorname{cl}\ge3\), \(|Z|\ge9\).  Their summaries are
  \(56+108+95+28=287\) filtered groups and \(6+13+5+1=25\) with a
  \(3\)-group automorphism group.  The corresponding outputs contain zero
  same-order cases.
* `C3_check5.g`–`C3_check8.g` partition the 9,310 groups of order 2187 into
  four chunks.  Their summaries are respectively
  `(2171,275,0)`, `(2229,311,0)`, `(925,391,0)`, and `(1710,369,0)`,
  where the fields are filtered groups, \(3\)-group-automorphism groups,
  and same-order cases.  Thus there are 7,035 broader-filter hits and
  1,346 groups with \(3\)-group automorphism group, with no same-order
  case.  The \(d(P)=2\) entries from these logs give the 43-entry profile
  used above.
* `C3_check9.g` is the focused rerun: it tests the whole \(d(P)=2\) family
  at both orders, emits every \(49\) retained ID and automorphism order,
  and ends with

  ```text
  COUNT 729 family 56 pg3 6
  COUNT 2187 family 262 pg3 43
  DONE
  ```

* `C3_screen.g` is self-contained and repeats the complete focused census.
  It verifies the catalogue sizes, family sizes, \(3\)-group-Aut counts,
  every strict order inequality, and the exact automorphism-order
  profiles.  Its sole terminal line is `SCREEN PASS`.

The profile table is an exact finite-census statement in GAP.  The final
no-orbit conclusion uses no unproved group-theoretic inference beyond order
being an isomorphism invariant.

## Relevance

The verified reductions for a nonconstant \(p\)-group automorphism cycle
already force one to the class-at-least-three, large-centre region.  This
targeted search extends the exact, constructive test beyond the certified
\(\le511\) window to every two-generated SmallGroups candidate of orders
729 and 2187.  It gives a clean obstruction for the complete finite family
\(\mathcal F\), including the Helleloid--Martin-style regime in which
\(\operatorname{Aut}(P)\) is itself a \(p\)-group: in this regime every
arrow strictly increases order, so closure is impossible.  It does not
exclude candidates leaving the family (in particular, candidates with
larger generator rank or with a successor of order above \(3^7\)).

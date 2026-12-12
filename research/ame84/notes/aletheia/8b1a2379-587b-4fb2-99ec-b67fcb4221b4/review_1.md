# Independent referee report on draft 1

**Verdict: revise.** The exact 512-word reduction, SAT encoding and torus phase test check out. There is a
counterexample to the stated four-qubit validation conclusion and a proof gap in the support-only twin
uniqueness claim. Neither affects the equivalence in Theorem 1 or the conditional eight-pair, cascade,
and 149-class results. The existence of an (8,4) support satisfying (S), and the existence of one satisfying
both (S) and (P), remain undecided here.

## Required revisions

1. **Lemma 3(2) proves uniqueness at a context, not at the whole profile (D,p).** Three supported words
   with one common context are impossible because they agree on five sites. The argument does not rule
   out one mate q on a component of the p-context graph and another mate q' on a disjoint component.
   By propagation, each component can have at most one mate. Under (S)+(P)+(H_d3), part 4 forces a shared
   component to be the whole graph, so global uniqueness does follow under those hypotheses. Narrow
   part 2 and the §5 status table, or supply a separate proof that uses only (S). Parts 3 and 4 can be
   proved for each specified pair of profiles independently, without any global uniqueness assumption.

   A targeted local check illustrates the missing step. Take p=000, q=111, q'=222 on D. Let A consist
   of the four contexts `(a,a,b,b,a XOR b)` for binary a,b, and let B be A with 2 added coordinatewise.
   Put p on A and B, q on A, and q' on B. The five matchings on the complete p-fibre have two
   4-components; q and q' share no context, and neither overlaps the other's component. The resulting
   16 partial words have minimum distance 3, never put more than two words in a 4-fibre, and close
   every rectangle with three already present corners, on every balanced cut. This is **not** a
   512-word completion or a counterexample to global uniqueness under (S); it shows why the
   stated local counting proof does not suffice. Likewise the 141 split matching multisets establish
   local compatibility only, not that the split case can occur in a complete support.

2. **§3 and §5: twin parity does not account for all phase obstructions observed.** The exact
   (4,2) census has 10 support-feasible, phase-infeasible supports; eight have a non-bipartite twin
   class, and **two are twin-free**. They are the even- and odd-parity subsets of the 4-cube. On each
   2|2 cut, equal total parity groups the rows and columns into two K22 blocks, but pairs within
   either subset have even distance, never distance one. On the even subset, using the draft's word
   encoding and checker block orientation, the rows for the ordered corners
   `(0,6,9,15)`, `(0,10,5,15)`, `(5,9,6,10)` have coefficients `+1,-1,-1` in an integer dependency.
   Their left sides cancel, while their right sides sum to `-1/2` modulo one. An individual bit
   flip transports the obstruction to the odd subset. Correct the categorical statement about all
   ten supports, the subsequent “every” sentence, and the §5 table. The capped (4,4) sample alone
   did show that correlation; the (6,2) census and the cited restricted (6,4) sample had no
   phase-negative examples, so cannot establish the converse.

## What survives review

- **Theorem 1, unconditional within the equality branch.** I rechecked the needed part of Cor. 2.2
  from the reviewed necessary-conditions draft. Its product-overlap polynomial bounds each
  coordinate probability below the required row norm squared, so each flattening row has at least
  two entries. At 512 words there are exactly two on each row and column; a one-column overlap
  between distinct rows would give a nonzero inner product. This proves the isolated K22 blocks.
  Their row orthogonality gives the rectangle phase condition and complementary squared moduli;
  conversely, those complementary moduli make the two magnitudes in each off-diagonal inner
  product equal, and the phase equation cancels them. Constant modulus is therefore genuinely WLOG
  for **existence in this branch**, not a restriction on the ambient AME problem. The existing
  additive and common-subgroup two-coset exclusions do not cover general (S).
- **Proposition 2 and lazy phase cuts.** The operations used to obtain `U A = R` are integer row
  additions and swaps; with the nonzero rows of `R` independent, the zero rows correspond to
  a full integer left-kernel basis in `U`. Even transformed sums on those rows are necessary and
  sufficient, and the nonzero rows can be solved over the rationals by back-substitution. The
  blocked word set is safe: if all its words reappear in a support satisfying (S), each of the
  certificate rectangles is still an isolated block. Changing orientation can only negate a
  row, which leaves the right side `1/2` unchanged modulo one and preserves certificate parity.
  The included synthetic control confirms the implementation is not silently restricted to signs.
- **Lemma 3(1), (3)–(5).** In a cut with D plus one context coordinate on one side, the known
  mate and context-neighbour force the fourth corner. Phase differences toggle by `1/2` on each
  edge, forbidding odd cycles. Under (H_d3) each vertex has at least three distinct neighbours
  among the five incidences. Every component is even (each matching restricts to a perfect
  matching on it), with size at least four. A bipartite 4-component has just two possible
  opposite neighbours per vertex, each with multiplicity at most two; degree five forces a
  contradiction. Thus a shared component spans all eight contexts and has equal independent
  halves; absence of internal agreements gives the Latin condition. Degree five among four
  opposite vertices forces a double edge at every vertex, giving the disjoint difference triple.
  The matching census corroborates these facts; it counts multisets containing a distinguished
  fixed matching, not orbits under its stabilizer and not full support configurations.
- **Lemma 4.** The count of words agreeing off a prescribed set gives the stated distance
  coefficients by inclusion–exclusion; only strength 4 and (H_d3) are used. Averaging and
  taking the nonnegative Hamming character sums recovers `B6 = 28 - 6 rbar`. The bound 149
  also uses the eight pairs per class, hence (P) as well. The formula family does not certify
  a support for any of its parameters. In particular the positivity calculation does not
  force zero distance-three neighbours. I did not verify the board's Lean proof of (H_d3);
  retain the explicit hypothesis where used.
- **§4 support SAT.** In a satisfying assignment every projection fibre has exactly two words.
  Row-pair variables force rows with a common incident column to have identical neighbourhoods;
  the two-sided degree constraint then gives precisely K22 components. Conversely choose those
  variables true exactly for row pairs that share a column. A local symbol permutation can
  send any one supported word to zero and preserves both (S) and (P); no other symmetry is
  imposed. `--dmin` remains a restriction, not a normalization. On a fixed support phase
  certificates are directly checkable; an `UNSAT` return from the SAT procedure is not a
  checked global certificate. For a future certified run, save the emitted phase clauses
  with their block equations and integer witnesses in addition to the SAT proof.

## Reproducibility and scope

From this directory, use the specified Python executable with `-B`. Replayed `validate_small.py`,
`twin_lemma_check.py`, `profile_macwilliams.py`, `explore_44.py`, the (4,2) CEGAR command, and the
positive-control `witnesses.main()` with its JSON output redirected in memory to preserve the archived
witnesses. The phase tally for the 20,000 (4,4) models reproduced: 2,956 infeasible
with non-bipartite twins, 995 feasible with twins, and 16,049 feasible without twins. The exact
matching totals were 141 split/non-bipartite, 2,629,832 connected/non-bipartite, and 18,352
connected/bipartite. The complete small support sets still agree in the (4,2) and (6,2) comparisons.
The (4,2) CEGAR return was `UNSAT` after 5 size-6 cuts, and the (8,2) run reported support-level
`UNSAT`; neither solver return is presented as a checked SAT proof.

`review_1_checks.py` reproduces the four-qubit counterexamples and their integer certificates, verifies
the local two-mate construction, checks five actual small CNF sizes, and checks all three archived
sign witnesses directly by integer row inner products on all balanced cuts. The archived (6,4)
positive witness has distance-one pairs; this independently confirms the claimed existence of such
a smaller-case example. The full (6,4) exploratory census prefixes are not needed for any proof here
and are not claimed as independently reproduced in full.

The (8,4) size-only results reproduce: 19,414,656 variables and 913,776,641 clauses; `--dmin 3`
adds 9,043,968 clauses. The alternate counts are 74,608,256 / 2,120,616,961 (totalizer) and
276,387,456 / 1,290,168,321 (sorting network). No target CNF was built or solved. Runtime limits,
smaller instances, prior restricted searches, and the separate SDP work give no target conclusion.
One practical next step is to add missing-fourth-corner clauses lazily to a SAT instance containing
only the exact fibre constraints. Each rejected support has a present three-corner rectangle with
its fourth corner absent, and any valid (S) support satisfies the resulting implication. This is a
finite exact variant, not a performance claim or a solver result.

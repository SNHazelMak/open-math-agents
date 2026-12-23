# L2c — verifier report 1

Verdict: **correct** (only cosmetic remarks).

## What was checked

1. **Reduction to classes of elements of order ≤ 2 (correct).** For abelian
   `A` and `C_2=<t>`, actions are `h ∈ Aut(A)` with `h^2=1`; conjugate `h`
   give isomorphic semidirect products via `(a,t) ↦ (k(a),t)`. One class
   representative per class (identity included, giving `A × C_2`) is
   therefore an exhaustive list for the split extensions `A ⋊ C_2`. The claim
   correctly does not assert the 392 groups are pairwise non-isomorphic.

2. **Action counts 60, 60, 100, 100, 72 (verified independently).**
   `L2c_ver1_r1..r5`: conjugacy classes recomputed in a *permutation*
   representation of `Aut(A)` (different class algorithm from the author's pc
   computation): same counts. Sum of class sizes equals a brute-force count of
   `{x ∈ Aut(A) : x^2 = 1}` over all elements: 576, 576, 2688, 2688, 4480.

3. **Automorphism orders (verified independently).** For every one of the 392
   actions I recomputed `|Aut G|` (autpgrp `.size`; NOT the `.group` field).
   Results per row: binary/non-binary = 57/3, 57/3, 97/3, 97/3, 60/12; minimum
   over *all* actions = 16384, 32768, 32768, 65536, 65536, attained only by
   2-group successors (7, 7, 7, 7, 2 minimizers, matching the screener's direct
   test counts); `nonincreasing = 0` in every row. Minimum non-binary orders:
   98304, 196608, 393216, 786432, 393216 — all above the displayed bounds, so
   "the displayed lower bounds apply to all 392 groups" holds.
   Full order spectra are in `L2c_ver1_r*.out`.

4. **Second Aut algorithm cross-check.** `L2c_ver1_solv`: for three minimizers
   of rows (128,4,2) and (64,8,2), `|Aut G|` recomputed with GAP's library
   `AutomorphismGroupSolvableGroup` / perm-group `AutomorphismGroup` agrees with
   autpgrp (16384, 32768).

5. **Small-case control of the enumeration method.** `L2c_ver1_small`: for
   shapes (4,2,2), (8,2,2), (4,4,2) the class-representative construction gives
   7, 14, 13 IdGroups, exactly equal to a brute-force search over all groups of
   order 32/64 having an abelian index-2 subgroup of the given type and an
   involution outside it. (Here the representatives are even pairwise
   non-isomorphic.) All have `|Aut G| > |G|`.

6. **Logical deductions (correct).** Every edge out of these groups strictly
   increases order (factor ≥ 8 for rows 1–2, ≥ 16 for rows 3–5), so no periodic
   orbit lies inside the family, and none of the groups can be the source `P`
   of an edge `P → Q` with `Q` of minimum order in a cycle (`|Q| ≤ |P|`).

7. **Author/screen scripts re-read.** `L2c_check1` uses `R.size` (correct),
   `L2c_check2` uses `AutSucc` (genuine image). Screen's stabilizer bound
   `|C_U(h)|·|{x : x·h(x)=1}|` is a valid lower bound (maps `a↦k(a), t↦xt`
   with `k ∈ C_U(h)`, `x h(x)=1` are distinct automorphisms).

## Findings

1. (cosmetic) The sentence "Conversely, a homomorphism is unchanged by the
   nonidentity automorphism of `C_2`" is muddled (`Aut(C_2)` is trivial); it is
   harmless since only exhaustiveness, not injectivity, is needed.
2. (cosmetic) "none of the 368 binary cases can be the source…" undersells the
   result: by item 3 none of all 392 can be.
3. (cosmetic) The table column "least |Aut G|" is the minimum over all actions
   (as check2 computes), coinciding with the binary minimum; worth stating.
4. (scope) A finite, modest elimination; it does not touch non-split
   extensions or other kernels, as the claim itself says.

No fatal, serious or fixable issues found.

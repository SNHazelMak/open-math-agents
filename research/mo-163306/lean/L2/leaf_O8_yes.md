# leaf O8 YES construction log

## Forced shape

- Case 2 forces `P/D = C4 x C2^2`, `M/D = C2^2`, and `N/D = C4`, with
  generators `t,b,c` where `tD` has order 4 and `bD,cD` are involutions.
- O8 has `b=2`, one common least CD member in all three overgroups,
  `s>=2`, `q=4`, and `H_N D=N`.  H2.9 forces
  `H_D=D,H_M=M,H_N=N,H_G=G` and `[K_D,D]=1`; thus the six groups
  `D,M,N,G_1,G_2,G_3` are top members of their intrinsic CD lattices and
  `K_D=Z(D)`.
- The construction therefore targets an exotic isomorphism `M~N`, a faithful
  `C2^2`-action on `N^ab`, and a symmetry cycling all three `G_i`, while avoiding
  the common small CD-descent subgroup that minimality would forbid.

## Candidate runs

1. `yes_leaf_O8/cand_1.g` (baseline symmetric r10 seed):
   score **77.5** at order 8192 (`MNmatch=0.5`, `Gmatch=1`).  The order-three
   automorphism makes all three overgroups exactly symmetric, but the chosen
   kernels have `M^ab=C4^2 C2^2` and `N^ab=C4 C2^4`.  A full ambient CD check
   gave `m(P)=262144` versus `|P||Z(P)|=32768`, so `H_P<P`.  H2.9 does not
   require `H_P=P`, so this ambient fact alone neither puts the seed in nor
   excludes it from O8.

2. `cand_2.g`, the best of the six stable sigma-invariant rank-four quotients:
   score **77.5** (`0.5`, `1`).  It is the same symmetry/abelianization failure.
3. `cand_3.g`--`cand_5.g`: each score **74.2857**
   (`MNmatch=3/7`, `Gmatch=1`).  Different orbit subspaces worsen centre or
   layer invariants without changing the `C4^2 C2^2` versus `C4 C2^4` gap.
4. `cand_6.g`: score **67.8571** (`2/7`, `1`).  Both kernel centres differ in
   size, although overgroup symmetry survives.
5. `cand_7.g`: score **60.3571** (`5/14`, `16/21` approximately).  Quotienting
   the opposite sigma-orbit loses both kernel matching and some exact
   overgroup symmetry in the evaluator invariants.
6. `cand_8.g`: score **19**, after an admissibility-agnostic class-5 search
   found a near-isomorphic kernel pair (10/14 evaluator invariants).  It dies
   immediately on the proved condition `N'` elementary with
   `|N/N'|=32<64`; thus the apparent kernel improvement is unavailable.
7. `cand_9.g`: score **74.2857** (`3/7`, `1`) from a second search filtered for
   the currently proved necessary conditions.  It again has the persistent
   abelianization gap, showing that admissibility filters do not remove it.
8. `cand_10.g`--`cand_12.g`: all score **74.2857** at order 16384
   (`MNmatch=3/7`, `Gmatch=1`).  These are all stable codimension-three
   central quotients of the same `2^17` p-quotient.  The extra central layer
   neither repairs kernel abelianization nor introduces a different
   overgroup obstruction.

## Structural lessons

1. A cyclic order-three automorphism of `P` gives the required three-overgroup
   isomorphism automatically, so the remaining problem is genuinely
   `M~N`, not G matching.
2. In the K-fixed symmetric family, `M^ab` consistently lost one `C4`-axis in
   exchange for two `C2`-axes relative to `N^ab`; all six admissible stable
   quotients kept this mismatch.
3. Kernel invariant improvement in a class-5 member came from an impermissible
   small elementary quotient `N/N'`; the evaluator's proved no-witness filters
   therefore discard it.
4. Central rank-three or rank-four sigma-stable quotients change centres and
   lower central layers but not the decisive `M^ab != N^ab` obstruction.
5. O8 additionally requires all six intrinsic CD tops `D,M,N,G_1,G_2,G_3` to
   be the whole group; a future exact construction must be checked against
   those six conditions, independently of the ambient CD top of `P`.

## NO-side diagnostic lemmas

- **O8 intrinsic-top test.** H2.9 gives `H_D=D,H_M=M,H_N=N` and
  `H_{G_v}=G_v`.  Thus any proposed O8 branch witness must have
  `m(X)=|X||Z(X)|` for each `X` among `D,M,N,G_1,G_2,G_3`; failure for any
  one rejects that proposal from the branch.  The ambient test
  `m(P)=|P||Z(P)|` is not an O8 consequence.
- No new impossible-branch lemma was established: the invariant failures above
  are features of the tested cycling family, not consequences forced from O8.
